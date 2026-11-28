"""Reproduce negative tail signs at either spectral endpoint using integers."""

import argparse
from fractions import Fraction
from math import atan2, ceil, exp, log1p, pi, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import bisect_phase, sign_at_x, spectral


def verify(order, parameter, outer_index, large):
    polynomial = spectral(order, parameter)
    c = float(parameter)
    speed = sqrt(1 + 1 / (4 * c)) + 1 / (2 * sqrt(c))
    a = speed**2
    capital_b = 1 + a
    log_k0 = 2 - capital_b * log1p(1 / a)

    def h(log_modulus):
        modulus = exp(log_modulus)
        radicand_increment = 4 * (a / capital_b) * (modulus / capital_b)
        delta = radicand_increment / (sqrt(1 + radicand_increment) + 1)
        return log_k0 + log_modulus + capital_b * (delta - log1p(delta / 2))

    def phase(log_modulus):
        return (order + 0.5) * atan2(pi, -h(log_modulus))

    previous = 0
    count = 0

    def check(modulus, expected):
        nonlocal previous, count
        observed = sign_at_x(polynomial, -modulus)
        if count == 0 and modulus < 1:
            raise ArithmeticError("The first checkpoint is outside the tail")
        if not previous < modulus or observed != expected:
            raise ArithmeticError(
                f"N={order}, c={parameter}, x={-modulus!r}: got {observed}, "
                f"expected {expected}"
            )
        previous = modulus
        count += 1

    for index in range(ceil(phase(0.0) / pi), order - outer_index):
        check(exp(bisect_phase(phase, 0.0, 40.0, index * pi)), (-1) ** (index + 1))
    for j in range(outer_index, -1, -1):
        modulus = (
            Fraction(4 * (order // 2)**2, (2 * j + 1)**2) if large
            else exp(bisect_phase(h, 0.0, 40.0, order / (j + 0.5)))
        )
        check(modulus, (-1) ** (order + j + 1))
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="check c tending to infinity")
    args = parser.parse_args()
    total = 0
    for n in (64, 65, 128, 129, 256, 257):
        parameters = (100, 10**8, 10**40) if args.large else (
            Fraction(1, n**2), Fraction(1, n), Fraction(8, n)
        )
        for c in parameters:
            verified = verify(n, c, 4 if args.large else 8, args.large)
            total += verified
            print(f"N={n}, c={c}: {verified} exact signs", flush=True)
    print(f"All {total} exact signs agree.")
