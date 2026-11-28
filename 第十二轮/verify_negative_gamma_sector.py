"""Check the far negative Gamma window with integer spectral evaluations."""

from fractions import Fraction
from math import atan2, ceil, exp, log, log1p, pi, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import bisect_phase, sign_at_x, spectral


def verify(order, exact_a, minimum_ratio, indices=None):
    """Approximate phase locations, then check ordered rational points exactly."""
    a = float(exact_a)
    shift = 1 + a
    log_k0 = 2 - shift * log1p(1 / a)

    def phase_over_pi(log_modulus):
        ratio = 4 * (a / shift) * (exp(log_modulus) / shift)
        delta = ratio / (sqrt(1 + ratio) + 1)
        h = log_k0 + log_modulus + shift * (delta - log1p(delta / 2))
        return (order + 0.5) * atan2(pi, -h) / pi

    minimum_modulus = minimum_ratio * exact_a
    lower = log(float(minimum_modulus))
    upper = max(lower + 1, 2 * log(2 * order + 2) + 2)
    if indices is None:
        indices = range(ceil(phase_over_pi(lower)), order + 1)
    if not indices:
        return 0

    parameter = exact_a / (exact_a - 1)**2
    polynomial = spectral(order, parameter)
    previous = Fraction(0)
    for index in indices:
        location = Fraction(exp(bisect_phase(phase_over_pi, lower, upper, index)))
        if location < minimum_modulus or location <= previous:
            raise ArithmeticError(f"Bad ordering or window at N={order}, a={exact_a}, j={index}")
        if sign_at_x(polynomial, -location) != (-1)**(index + 1):
            raise ArithmeticError(f"Wrong sign at N={order}, a={exact_a}, j={index}")
        previous = location
    return len(indices)


if __name__ == "__main__":
    total = 0
    parameters = (Fraction((1 << 64) + 1, 1 << 64), Fraction(2), Fraction(8), Fraction(64))
    windows = (
        (Fraction(5), (2, 3, 32, 33, 404, 405), parameters),
        (Fraction(1), (64, 65), parameters),
        (Fraction(1, 2), (404, 405), parameters),
        (Fraction(1, 4), (32, 33, 404, 405), (Fraction(64), Fraction(128))),
    )
    for ratio, orders, sector_parameters in windows:
        for steps in orders:
            for a in sector_parameters:
                checked = verify(steps, a, ratio)
                total += checked
                print(f"N={steps}, a={a}, r/a>={ratio}: {checked} exact signs", flush=True)
    for steps in (404, 405):
        checked = verify(steps, Fraction(8), Fraction(1, 16), indices=(245, 270, 305))
        total += checked
        print(f"N={steps}, a=8, Gamma continuation below r=a/2: {checked} exact signs", flush=True)
    print(f"{total} exact signs passed")
