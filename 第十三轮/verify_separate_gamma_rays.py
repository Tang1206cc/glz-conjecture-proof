"""Verify the separate-ray constants and bracket selected exact phase points."""

from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly
from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import spectral


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def ball(value):
    exact = Fraction(value)
    return arb(fmpq(exact.numerator, exact.denominator))


def scalar_bounds():
    with ctx.workprec(160):
        pi = arb.pi()
        half = ball("0.5")
        check((ball(3) / (9 + pi**2).sqrt()) > ball("0.69"), "fast cosine")
        check((pi / 3).atan() < ball("0.81"), "fast angle")
        check(ball(Fraction(65, 64)) * ball(Fraction(97, 64)).log()
              + ball(64).log() / 64 < half, "slow saddle real part")
        check(2 > 2 / pi and 3 > 8 / pi and 3 * pi / (2 * arb(5).sqrt()) > 2,
              "slow ray projection")
        check(half.cosh() * (half / 12 + ball(Fraction(1, 3))) < ball("0.43"),
              "cubic deviation")
        check(2 * ((-half).exp() - half) > ball("0.21")
              and 2 * (1 - (-half).exp()) > ball("0.78"), "affine tail")
        tau = ball(310)
        error = ball("0.43") / (ball("0.57")**2 * (pi * tau).sqrt())
        error += 4 * (-ball("0.69") * ball("0.21") * tau).exp() / (
            ball("0.69") * ball("0.78") * (pi * tau).sqrt())
        check(error < ball("0.05"), "Gaussian error")
        check(((16 + 1 + arb(16).log())**2 + pi**2).sqrt() / 64 < ball("0.32"),
              "relative phase height")
        m = ball("400.5")
        check(m / ball("1.28") > 310 and (1 - 4 / m) / 2 > ball("0.49"),
              "Gamma envelope")
        check(4 * m**2 / ((m - 1) * (m - 2)) < 5
              and 30 / ball("0.49") * (half.exp() / 2)**m < ball("0.01"),
              "Gamma lower tail")
        check(ball("0.405").cos() - ball("0.06") > ball("0.85")
              and (-ball("0.81")).exp() > ball("0.44")
              and ball("0.85") * ball("0.44") > ball("0.35")
              and (pi / 2).exp() < 5, "fast and slow weight bounds")
        check(120 * (1 + (10 * m).log() / 2) * ball("0.16")**m < ball("0.001"),
              "unbounded slow estimate")
    print("Verified separate-ray constants", flush=True)


def phase_samples(order, exact_a):
    a = mp.mpf(exact_a)
    midpoint_order = order + mp.mpf("0.5")
    m = ball(str(midpoint_order))
    arb_a = ball(exact_a)

    def height(radius):
        scaled = 4 * a * radius / (1 + a)**2
        shift = scaled / (1 + mp.sqrt(1 + scaled))
        return 2 + mp.log(radius) + (
            1 + a) * (shift - mp.log1p(1 / a) - mp.log1p(shift / 2))

    def arb_height(radius):
        scaled = 4 * arb_a * radius / (1 + arb_a)**2
        shift = scaled / (1 + (1 + scaled).sqrt())
        return 2 + radius.log() + (
            1 + arb_a) * (shift - (1 / arb_a).log1p() - (shift / 2).log1p())

    c = Fraction(exact_a, (exact_a - 1)**2)
    polynomial = arb_poly(fmpz_poly(spectral(order, c)))
    tested = []
    for j in (3 * order // 4, 9 * order // 10, order - 8, order):
        pi = arb.pi()
        target = pi / (pi * (m - j) / m).tan()
        check(target > 3, f"phase height N={order} a={exact_a} j={j}")
        if arb_height(arb_a / 4) < target:
            continue
        check(arb_height(arb_a / 4) > target, "uncertain outer window")
        mp_target = mp.pi / mp.tan(mp.pi * (midpoint_order - j) / midpoint_order)
        low, high = mp.mpf(1), a / 4
        for _ in range(1900):
            midpoint = (low + high) / 2
            if height(midpoint) > mp_target:
                high = midpoint
            else:
                low = midpoint
        radius = Fraction(mp.nstr((low + high) / 2, 580))
        margin = Fraction(1, 10**545)
        left, right = ball(radius - margin), ball(radius + margin)
        check(left > 1 and right < arb_a / 4, "strict radius window")
        check(arb_height(left) < target < arb_height(right), "exact phase bracket")
        s = 1 / (1 + left.union(right))
        check(polynomial(s) * (-1)**j > 0, f"phase sign N={order} a={exact_a} j={j}")
        tested.append(j)
    print(f"N={order}, a={exact_a}, certified exact phases j={tested}", flush=True)
    return len(tested)


if __name__ == "__main__":
    scalar_bounds()
    with mp.workdps(600), ctx.workprec(32768):
        count = sum(
            phase_samples(order, a)
            for order in (420, 421)
            for a in (65, 400, 10**6, 10**12)
        )
    print(f"{count} certified phase signs", flush=True)
