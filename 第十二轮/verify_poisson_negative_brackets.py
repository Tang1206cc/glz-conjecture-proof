"""Replay the near-zero integer phase window with outer-rounded polynomial signs."""

from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly
from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import spectral


def check_constants():
    """Check the worst-case numerical bounds used in the Poisson proof."""
    n = arb(364)
    m = n + arb("0.5")
    pi = arb.pi()
    log_limit = (16 * n).log()
    max_rate = 9 * n.sqrt() / 4
    ratio = 1 / (128 * n)
    wt = (1 - ratio)**(-m)
    assert log_limit > 8
    assert (3 * pi / 4).exp() * arb(2).sqrt() < 15
    assert (arb(11) / 18).exp() - 1 < arb("0.85")
    assert wt - 1 < arb("0.009")
    assert m * ratio * wt / (1 - ratio) < arb("0.0081")
    assert ((max_rate + 2 * arb(2).log())**2 + pi**2).sqrt() < arb("2.35") * n.sqrt()
    assert arb(1).exp() * arb("2.35") * n.sqrt() / m < arb("0.35")
    assert arb("0.85") * arb("2.35") * n.sqrt() / (m - 1) + arb("1.85") * arb("0.009") + 17 * arb("0.35")**m < arb("0.13")
    assert (1 + arb(3) / 16) * arb("1.87") + (2 + arb(3) / 8) * arb("0.016") < arb("2.4")
    assert (m / 2) * (8 * pi**2) / (max_rate**2 + 9 * pi**2) > arb("7.4")
    assert 1 + (max_rate**2 + 9 * pi**2) / (12 * pi**2 * (m / 2 - 1)) < arb("1.10")
    assert arb("1.1") * (-arb("7.4")).exp() < arb("0.00075")
    assert m * pi / (16 * n * (log_limit - 1 / (16 * n))**2) < arb("0.004")
    print("Poisson numerical bounds verified", flush=True)


def verify(n, exact_a):
    parameter = exact_a / (exact_a - 1)**2
    a = mp.mpf(exact_a.numerator) / exact_a.denominator
    m = n + mp.mpf("0.5")
    log_k = 2 - (1 + a) * mp.log1p(1 / a)
    low = int(mp.sqrt(n) / 2)
    high = int(m * mp.atan(mp.pi / mp.log(16 * n)) / mp.pi)
    radii = [Fraction(mp.nstr(mp.exp(-mp.mpf(n) / low - log_k), 58))]

    for index in range(low + 1, high + 1):
        exact_h = mp.pi / mp.tan(mp.pi * index / m)
        left, right = exact_h, exact_h + mp.mpf(1) / (16 * n)
        for _ in range(120):
            rate = (left + right) / 2
            r = mp.exp(-rate - log_k)
            scaled = 4 * a * r / (1 + a)**2
            delta = scaled / (1 + mp.sqrt(1 + scaled))
            shift = (1 + a) * (delta - mp.log1p(delta / 2))
            if rate - shift < exact_h:
                left = rate
            else:
                right = rate
        radii.append(Fraction(mp.nstr(mp.exp(-(left + right) / 2 - log_k), 58)))

    if any(x >= y for x, y in zip(radii, radii[1:])):
        raise ArithmeticError(f"Unordered negative phase points for {(n, exact_a)}")

    polynomial = fmpz_poly(spectral(n, parameter))
    with ctx.workprec(8192):
        points = [1 / (1 + radius) for radius in radii]
        values = arb_poly(polynomial).evaluate(
            [arb(fmpq(point.numerator, point.denominator)) for point in points],
            algorithm="iter",
        )
        # In s=1/(1-x), the polynomial has the opposite sign to P at x<0.
        for index, value in enumerate(values, low):
            if not value * (-1)**index > 0:
                raise ArithmeticError(f"Uncertified negative phase sign at {(n, exact_a, index)}")
    print(f"N={n}, a={exact_a}: {high-low} negative Poisson brackets", flush=True)
    return high - low


if __name__ == "__main__":
    with ctx.workprec(160):
        check_constants()
    with mp.workdps(90):
        parameters = [Fraction(10**8), Fraction(9), Fraction(2), Fraction(3, 2),
                      1 + Fraction(1, 2**120)]
        brackets = sum(verify(n, a) for n in (364, 400, 401) for a in parameters)
        print(f"{brackets} independent negative-axis sign brackets", flush=True)
