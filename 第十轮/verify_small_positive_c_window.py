"""Replay exact root counts at the small positive spectral threshold."""

import argparse

from flint import fmpq, fmpq_poly


def variations(values):
    signs = [value > 0 for value in values if value]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def sturm(poly):
    if poly.degree() == 0:
        return [poly]
    chain = [poly, poly.derivative()]
    while chain[-1].degree() > 0:
        remainder = -(chain[-2] % chain[-1])
        assert remainder, "Repeated root in the normalized polynomial"
        chain.append(remainder / abs(remainder.leading_coefficient()))
    return chain


def verify(n):
    s = fmpq_poly([0, 1])
    v = s * (s - 1)
    harmonic = sum(fmpq(1, k) for k in range(1, n + 2))
    c = 1 / (1000 * n * n * harmonic)
    f = h = s
    for j in range(1, n + 1):
        previous = f
        f = s * v * h.derivative()
        h = f + c * v * previous.derivative()
        for polynomial, negative_count in ((f, j // 2), (h, (j + 1) // 2)):
            fixed = s ** (j + 1 - negative_count) * (s - 1)
            reduced, remainder = divmod(polynomial, fixed)
            assert not remainder and reduced(0) and reduced(1)
            chain = sturm(reduced)
            negative_infinity = variations(
                entry.leading_coefficient() * (-1) ** entry.degree() for entry in chain
            )
            at_zero = variations(entry(0) for entry in chain)
            at_one = variations(entry(1) for entry in chain)
            assert negative_infinity - at_zero == negative_count
            assert at_zero - at_one == j - 1
            assert reduced.degree() == negative_count + j - 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", type=int, nargs="*", default=[*range(2, 17), 20, 24])
    args = parser.parse_args()
    if any(n < 2 for n in args.steps):
        parser.error("Steps must be at least 2")
    for n in args.steps:
        verify(n)
        print(f"N={n}: both path polynomials passed exact Sturm counts at all {n} prefixes", flush=True)
