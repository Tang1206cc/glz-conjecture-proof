"""Prove positivity of the total-step spectral discriminants through a finite N.

Requires python-flint. The spectral recurrence and the GLZ insertion recurrence
are compared as polynomials before eliminating the root variable.
"""
import argparse
from math import factorial

from flint import fmpq_poly, fmpz_mpoly_ctx, fmpz_poly


ring = fmpz_mpoly_ctx.get(("s", "c"))
s, c = ring.gens()
t = fmpz_poly([0, 1])


def insert(poly, parameter):
    return t * (1 + t) * poly.derivative() + (1 + parameter * t) * poly


def glz_rows(through):
    rows = {1: [fmpz_poly([1]), 1 + 2 * t]}
    zero = fmpz_poly()
    for k in range(2, through + 1):
        old = rows[k - 1]
        rows[k] = [
            insert(
                (old[h] if h < len(old) else zero)
                + (insert(old[h - 1], k + 1) if h else zero),
                k + 1,
            )
            for h in range(min(k, through - k) + 1)
        ]
    return rows


def glz_spectral(n, rows):
    degree = n // 2
    terms = {}
    for h in range(degree + 1):
        k = n - h
        coefficient = rows[k][h](t - 1)
        for j, value in enumerate(coefficient):
            if value:
                terms[(j + degree - h, h)] = value
    return ring.from_dict(terms)


def verify_jacobi_coefficients(n, rows):
    # Finite hypergeometric ratio after reversal, without evaluating roots.
    d, e = divmod(n, 2)
    total = [
        factorial(2 * n - h)
        // (2 ** (n - 2 * h) * 3 ** h * factorial(n - 2 * h) * factorial(h))
        for h in range(d + 1)
    ]
    if total != [int(rows[n - h][h].leading_coefficient()) for h in range(d + 1)]:
        raise ArithmeticError("The independent total-mass formula disagrees")
    reversed_coeffs = total[::-1]
    for j in range(d):
        left = 8 * (j + 1) * (2 * e + 1 + 2 * j) * reversed_coeffs[j + 1]
        right = 3 * (d - j) * (2 * n - d + 1 + j) * reversed_coeffs[j]
        if left != right:
            raise ArithmeticError("The normalized Jacobi coefficient ratio disagrees")


def variations(signs):
    return sum(left != right for left, right in zip(signs, signs[1:]))


def verify_unit_parameter_roots(poly, n):
    coeffs = {}
    for (power, _), number in poly.to_dict().items():
        coeffs[power] = coeffs.get(power, 0) + number
    current = fmpz_poly([coeffs.get(i, 0) for i in range(max(coeffs) + 1)])
    following = current.derivative()
    sign_rows = [[], [], [], []]  # at -infinity, 0, 1, +infinity
    while current:
        lead = 1 if current.leading_coefficient() > 0 else -1
        sign_rows[0].append((-1) ** current.degree() * lead)
        for column, value in ((1, current(0)), (2, current(1))):
            if value:
                sign_rows[column].append(1 if value > 0 else -1)
        sign_rows[3].append(lead)
        if not following:
            if current.degree():
                raise ArithmeticError("Repeated spectral root at c=1")
            break
        remainder = (-(fmpq_poly(current) % fmpq_poly(following))).numer()
        if remainder:
            remainder //= remainder.content()
        current, following = following, remainder
    counts = list(map(variations, sign_rows))
    expected = (n // 2, n - 1, 0)
    if tuple(a - b for a, b in zip(counts, counts[1:])) != expected:
        raise ArithmeticError("Unexpected root count in s at c=1")


def verify(through):
    if through < 2:
        raise ValueError("Choose a maximum total step count of at least two")
    rows = glz_rows(through)
    f = h = s
    for n in range(1, through + 1):
        old_f = f
        f = s**2 * (s - 1) * h.derivative("s")
        h = f + c * s * (s - 1) * old_f.derivative("s")
        factor = s ** (n + 1 - n // 2) * (s - 1)
        q = f // factor
        if factor * q != f or q != glz_spectral(n, rows):
            raise ArithmeticError("The two spectral recurrences disagree")
        verify_jacobi_coefficients(n, rows)
        if n == 1:
            continue
        degree = n - 1 + n // 2
        terms = q.to_dict()
        if any(i == degree and j for i, j in terms) or terms.get((degree, 0), 0) <= 0:
            raise ArithmeticError("The leading spectral coefficient depends on c")
        verify_unit_parameter_roots(q, n)
        disc = q.discriminant("s").to_dict()
        lowest = (n // 2) * (n // 2 - 1)
        highest = max(j for i, j in disc)
        if any(i for i, j in disc) or min(j for i, j in disc) != lowest:
            raise ArithmeticError("Unexpected variable or initial discriminant power")
        if n <= 20 and set(disc) != {(0, j) for j in range(lowest, highest + 1)}:
            raise ArithmeticError("Unexpected gap in the discriminant support")
        if any(value <= 0 for value in disc.values()):
            raise ArithmeticError("A discriminant coefficient is nonpositive")
        print(f"N={n}  s-degree={degree}  positive discriminant coefficients, endpoint powers {lowest}..{highest}",
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=20)
    verify(parser.parse_args().through)
