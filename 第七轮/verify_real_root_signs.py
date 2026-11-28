"""Certify simple negative GLZ roots with ordered dyadic samples and Arb signs."""

import argparse
import hashlib
import json
from math import comb, factorial
from multiprocessing import get_context
from pathlib import Path

from flint import arb, arb_poly, ctx

from verify_negative_axis import ONE, ZERO, defining_nodes, insert, reciprocal


def sample_grid(parts):
    # Only the resulting dyadic points and their strict order enter the proof.
    with ctx.workprec(80):
        pi = arb.pi()
        points = [-( -pi/(pi*j/parts).tan()).exp().mid()
                  for j in range(1, parts//2)]
    if not (points and 0 > points[0] and points[-1] > -1
            and all(a > b for a, b in zip(points, points[1:]))):
        raise ValueError("Grid lacks the required strict ordering")
    return points


def certified_signs(values):
    signs = []
    for value in values:
        if value > 0:
            signs.append(1)
        elif value < 0:
            signs.append(-1)
        else:
            signs.append(0)
    return signs


def evaluate_signs_adaptively(poly, points):
    maximum = ctx.prec
    precision = min(128, maximum)
    unresolved = list(range(len(points)))
    signs = [0] * len(points)
    while unresolved:
        with ctx.workprec(precision):
            values = arb_poly(poly).evaluate(
                [points[index] for index in unresolved], algorithm="iter"
            )
        next_unresolved = []
        for index, sign in zip(unresolved, certified_signs(values)):
            signs[index] = sign
            if not sign:
                next_unresolved.append(index)
        if precision == maximum:
            break
        unresolved = next_unresolved
        precision = min(maximum, 2 * precision)
    return signs


def negative_root_count(poly, grid, adaptive=False):
    degree = poly.degree()
    p = arb_poly(poly)
    reversed_poly = reciprocal(poly, degree)
    parity = -1 if degree % 2 else 1
    # Increasing |x|. Last sign is from the positive leading coefficient.
    if adaptive:
        left = evaluate_signs_adaptively(poly, grid)
        right = evaluate_signs_adaptively(reversed_poly, grid)
    else:
        left = certified_signs(p.evaluate(grid, algorithm="iter"))
        right = certified_signs(arb_poly(reversed_poly).evaluate(grid, algorithm="iter"))
    signs = [1] + left + certified_signs([p(-1)])
    signs += [parity*s for s in reversed(right)] + [parity]
    definite = [s for s in signs if s]
    return sum(a != b for a, b in zip(definite, definite[1:])), signs


def verify_column(k, i, poly, grid, precision, adaptive):
    degree = 2*k-i-1
    mass = factorial(3*k-i)//(3**(k-i)*2**i*factorial(k-i)*factorial(i))
    if (poly.degree() != degree or poly[0] != comb(k, i)
            or poly[degree] <= 0 or poly(1) != mass):
        raise ArithmeticError(f"Normalization failed at {(k, i)}")
    with ctx.workprec(precision):
        count, signs = negative_root_count(poly, grid, adaptive)
    if count != degree:
        raise ArithmeticError(f"Unresolved {(k, i)}: {count}/{degree}")
    return count, bytes(sign+1 for sign in signs)


def initialize_worker(k, row, grid, precision, adaptive):
    global worker_inputs
    worker_inputs = k, row, grid, precision, adaptive


def verify_worker_column(i):
    k, row, grid, precision, adaptive = worker_inputs
    return verify_column(k, i, row[i], grid, precision, adaptive)


def verify_row(k, row, grid, precision, workers, adaptive):
    if workers == 1:
        return [verify_column(k, i, poly, grid, precision, adaptive)
                for i, poly in enumerate(row)]
    # The immutable FLINT polynomials and grid are inherited without pickling.
    # Single-threaded FLINT avoids inheriting an active native worker pool.
    with get_context("fork").Pool(
        workers, initializer=initialize_worker,
        initargs=(k, row, grid, precision, adaptive),
    ) as pool:
        return pool.map(verify_worker_column, range(len(row)))


def verify(first, last, workers=1, adaptive=False):
    if workers > 1 and ctx.threads != 1:
        raise ValueError("Use single-threaded FLINT with forked verifier workers")
    prev = [ONE]
    reference_order = min(last, 9)
    nodes = defining_nodes(reference_order, 2*reference_order)
    rows = []
    for k in range(1, last+1):
        row = []
        for i in range(k+1):
            length = 3*k-i
            keep = prev[i] if i < k else ZERO
            delete = prev[i-1] if i else ZERO
            f = insert(insert(keep, length-3)+delete, length-2)
            row.append(f)
            if k <= reference_order:
                for j in range(f.degree()+1):
                    coeff = sum((-1)**v * comb(length+1, v) * nodes[j+1-v][k][i]
                                for v in range(j+1))
                    if coeff != f[j]:
                        raise ArithmeticError(f"Definition mismatch at {(k, i, j)}")
        if k >= first:
            parts = 4*k + 4
            precision = max(128, 3*k)
            columns = verify_row(k, row, sample_grid(parts), precision, workers, adaptive)
            roots = sum(count for count, _ in columns)
            uncertain = sum(signs.count(1) for _, signs in columns)
            digest = hashlib.sha256()
            for _, signs in columns:
                digest.update(signs)
            rows.append(dict(k=k, polynomials=k+1, distinct_negative_roots=roots,
                             precision_bits=precision, grid_parts=parts,
                             undetermined_sample_signs=uncertain,
                             sign_sha256=digest.hexdigest()))
            if k % 16 == 0 or k == last:
                print(f"Verified through {k}", flush=True)
        prev = row
    return dict(orders=[first, last], independent_definition_through=reference_order,
                polynomials=sum(row["polynomials"] for row in rows),
                distinct_negative_roots=sum(row["distinct_negative_roots"] for row in rows),
                rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=1,
                        help="independent column verifier processes on Unix")
    parser.add_argument("--adaptive", action="store_true",
                        help="start at 128 bits and reevaluate unresolved signs only")
    args = parser.parse_args()
    if not 1 <= args.first <= args.through:
        parser.error("Require 1 <= first <= through")
    if args.workers < 1:
        parser.error("--workers must be positive")
    result = verify(args.first, args.through, args.workers, args.adaptive)
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(f"{result['polynomials']} polynomials, {result['distinct_negative_roots']} roots")
