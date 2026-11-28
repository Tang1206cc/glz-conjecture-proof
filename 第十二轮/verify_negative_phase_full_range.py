"""Replay all negative-axis integer brackets at representative wedge parameters."""

from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly
from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import spectral


def verify(order, exact_a):
    parameter = exact_a / (exact_a - 1)**2
    a = mp.mpf(exact_a.numerator) / exact_a.denominator
    b = 1 + a
    m = order + mp.mpf("0.5")
    log_k = 2 - b * mp.log1p(1 / a)
    near = int(mp.sqrt(order) / 2)

    def height(log_r):
        scaled = 4 * a * mp.exp(log_r) / b**2
        shift = scaled / (1 + mp.sqrt(1 + scaled))
        return log_r + log_k + b * (shift - mp.log1p(shift / 2))

    logarithms = [-mp.mpf(order) / j - log_k for j in range(1, near + 1)]
    for j in range(near + 1, order + 1):
        target = -mp.pi / mp.tan(mp.pi * j / m)
        low, high = logarithms[-1], mp.log(10**9)
        if not height(low) < target < height(high):
            raise ArithmeticError(f"Unbracketed phase at N={order}, a={exact_a}, j={j}")
        for _ in range(185):
            middle = (low + high) / 2
            if height(middle) < target:
                low = middle
            else:
                high = middle
        logarithms.append((low + high) / 2)

    radii = [Fraction(mp.nstr(mp.exp(value), 88)) for value in logarithms]
    if any(left >= right for left, right in zip(radii, radii[1:])):
        raise ArithmeticError(f"Unordered probes at N={order}, a={exact_a}")

    polynomial = arb_poly(fmpz_poly(spectral(order, parameter)))
    locations = [1 / (1 + radius) for radius in radii]
    samples = [arb(fmpq(point.numerator, point.denominator)) for point in locations]
    values = polynomial.evaluate(samples, algorithm="iter")
    for index, value in enumerate(values, 1):
        if not value * (-1)**index > 0:
            raise ArithmeticError(f"Uncertified sign at N={order}, a={exact_a}, point={index}")
    print(f"N={order}, a={exact_a}: {order - 1} negative brackets", flush=True)
    return order - 1


if __name__ == "__main__":
    with mp.workdps(105), ctx.workprec(8192):
        parameters = (1 + Fraction(1, 2**80), Fraction(4), Fraction(6), Fraction(8),
                      Fraction(16), Fraction(32), Fraction(64))
        count = sum(verify(order, a) for order in (400, 401) for a in parameters)
        print(f"{count} certified negative-axis root brackets", flush=True)
