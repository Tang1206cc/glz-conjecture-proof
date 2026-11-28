"""Exact finite GLZ checks. Requires python-flint. Run with --through K."""
import argparse
import json
from math import comb, factorial

from flint import fmpz_poly


X = fmpz_poly([0, 1])
ONE = fmpz_poly([1])
ZERO = fmpz_poly([])


def insert(f, length):
    return (1 + length * X) * f + X * (1 - X) * f.derivative()


def reciprocal(f, degree):
    return fmpz_poly([f[i] for i in range(degree, -1, -1)])


def certify_positive(poly):
    """Certify positivity for 0 <= u < infinity by exact interval subdivision."""
    degree = poly.degree()
    stack = [(poly, 0)]
    leaves = 0
    deepest = 0
    while stack:
        restricted, depth = stack.pop()
        if restricted[0] <= 0 or restricted[degree] <= 0:
            raise ArithmeticError("Nonpositive endpoint in the homogeneous chart")
        if all(c >= 0 for c in restricted):
            leaves += 1
            deepest = max(deepest, depth)
            continue
        if depth >= 512:
            raise ArithmeticError("Subdivision depth exceeded; no certificate")
        # u maps to u/(2+u) for the left child and 1+2u for the right.
        # The left polynomial is (2+u)^degree times the original at u/(2+u).
        right = restricted(1 + 2 * X)
        left = reciprocal(reciprocal(restricted, degree)(1 + 2 * X), degree)
        stack.extend(((right, depth + 1), (left, depth + 1)))
    return leaves, deepest


def count_distinct_positive(restricted):
    """Exact open-half-line Descartes count, splitting until at most one variation."""
    total = 0
    stack = [(restricted, 0)]
    while stack:
        f, depth = stack.pop()
        signs = [c > 0 for c in f if c]
        variations = sum(a != b for a, b in zip(signs, signs[1:]))
        if variations <= 1:
            total += variations
            continue
        if depth >= 512:
            raise ArithmeticError("Incomplete root isolation")
        if f(1) == 0:
            total += 1
            f, remainder = divmod(f, X - 1)
            if remainder or f(1) == 0:
                raise ArithmeticError("Non-simple subdivision root or inexact division")
        degree = f.degree()
        right = f(1 + 2 * X)
        left = reciprocal(reciprocal(f, degree)(1 + 2 * X), degree)
        stack.extend(((left, depth + 1), (right, depth + 1)))
    return total


def defining_nodes(max_k, max_node):
    """h_k(1(1+z),...,n(n+z)) as a polynomial in z for each small n,k."""
    h = [ONE] + [ZERO] * max_k
    result = {}
    for n in range(1, max_node + 1):
        for k in range(1, max_k + 1):
            h[k] = h[k] + (n * n + n * X) * h[k - 1]
        result[n] = h.copy()
    return result


def verify(through):
    reference_order = min(through, 9)
    nodes = defining_nodes(reference_order, 2 * reference_order)
    prev = [ONE]
    counts = []
    for k in range(1, through + 1):
        row = []
        roots = 0
        for i in range(k + 1):
            total = 3 * k - i
            keep = prev[i] if i < k else ZERO
            delete = prev[i - 1] if i else ZERO
            f = insert(insert(keep, total - 3) + delete, total - 2)
            if f.degree() != 2 * k - i - 1 or f[0] != comb(k, i):
                raise ArithmeticError("GLZ degree or constant term mismatch")
            if f(1) != factorial(total) // (
                3 ** (k - i) * 2**i * factorial(i) * factorial(k - i)
            ):
                raise ArithmeticError("GLZ total mass mismatch")
            if k <= reference_order:
                # The original generating-function definition, independent of insertion.
                for j in range(f.degree() + 1):
                    expected = sum(
                        (-1) ** r * comb(total + 1, r) * nodes[j + 1 - r][k][i]
                        for r in range(j + 1)
                    )
                    if f[j] != expected:
                        raise ArithmeticError("Defining coefficient mismatch")
            count = count_distinct_positive(f(-X))
            if count != f.degree():
                raise ArithmeticError("The degree is not exhausted by distinct negative roots")
            roots += count
            row.append(f)
        leaves = deepest = 0
        for i in range(1, k):
            delta = row[i] ** 2 - row[i - 1] * row[i + 1]
            count, depth = certify_positive(delta(-X))
            leaves += count
            deepest = max(deepest, depth)
        counts.append(dict(k=k, polynomials=k + 1, distinct_negative_roots=roots,
                           determinants=k - 1, positive_leaves=leaves, depth=deepest))
        prev = row
    return dict(
        through=through,
        total=sum(s["determinants"] for s in counts),
        polynomials=sum(s["polynomials"] for s in counts),
        distinct_negative_roots=sum(s["distinct_negative_roots"] for s in counts),
        independent_definition_through=reference_order,
        rows=counts,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=24)
    args = parser.parse_args()
    if args.through < 1:
        parser.error("--through must be positive")
    print(json.dumps(verify(args.through), indent=2))
