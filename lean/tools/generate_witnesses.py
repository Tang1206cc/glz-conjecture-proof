"""Propose rational witnesses for the GLZ Lean checker. Requires python-flint."""
import argparse
from fractions import Fraction
from functools import cache
from math import floor

from flint import ctx, fmpz_poly


def step(d, coefficients):
    a = coefficients + [0]
    return [0] + [
        (j + 1) * a[j + 1] + (d - j) * a[j] for j in range(len(coefficients))
    ]


@cache
def coefficients(h, i):
    if h == i == 0:
        return [1]
    n = 3 * h + 2 * i
    values = [0] * (2 * h + i + 1)
    if h:
        values = step(n - 1, step(n - 2, coefficients(h - 1, i)))
    if i:
        deleted = step(n - 1, coefficients(h, i - 1))
        values = [x + y for x, y in zip(values, deleted, strict=True)]
    return values


def choose_dyadic(left, right):
    if left >= right:
        raise ValueError("Root approximations did not give a nonempty interval")
    denominator = 1
    while True:
        numerator = floor(left * denominator) + 1
        if numerator < right * denominator:
            return Fraction(numerator, denominator)
        denominator *= 2


def integer_value(poly, point):
    scale, value = 1, 0
    for coefficient in reversed(poly):
        scale *= point.denominator
        value = coefficient * scale + point.numerator * value
    return value


def probes(k, i):
    if k == 0:
        return "[(0, 0)]"
    poly = coefficients(k - i, i)
    with ctx.workprec(max(160, 4 * k)):
        approximations = []
        for root, multiplicity in fmpz_poly(poly[1:]).complex_roots():
            if not root.imag.contains(0) or multiplicity != 1:
                raise ValueError(f"Cannot separate roots of column {(k, i)}")
            mantissa, exponent = root.real.mid().man_exp()
            approximations.append(int(mantissa) * Fraction(2) ** int(exponent))
    roots = sorted(approximations) + [Fraction(0)]
    points = [Fraction(floor(roots[0]) - 1)]
    points.extend(choose_dyadic(a, b) for a, b in zip(roots, roots[1:]))
    points.append(Fraction(1))
    if len(points) != len(poly) or any(
        a >= b or integer_value(poly, a) * integer_value(poly, b) >= 0
        for a, b in zip(points, points[1:])
    ):
        raise ValueError(f"Proposed probes failed the integer test for {(k, i)}")
    return "[" + ", ".join(f"({q.numerator}, {q.denominator - 1})" for q in points) + "]"


def witness_table(k):
    rows = [
        "    [" + ",\n     ".join(probes(n, i) for i in range(n + 1)) + "]"
        for n in range(k + 1)
    ]
    return "  [\n" + ",\n".join(rows) + "]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("--deleted", type=int, help="emit one standalone Lean example")
    args = parser.parse_args()
    if args.order < 0 or args.deleted is not None and not 0 <= args.deleted <= args.order:
        parser.error("Require order ≥ 0 and 0 ≤ deleted ≤ order")
    if args.deleted is None:
        print(witness_table(args.order))
    else:
        print("import GLZ.Certificates\nopen GLZ")
        print("set_option maxRecDepth 65536\nset_option maxHeartbeats 16000000")
        print(f"example : RealRooted (A {args.order} {args.deleted}) :=")
        print(f"  realRooted_of_check (xs := {probes(args.order, args.deleted)}) (by decide +kernel)")
