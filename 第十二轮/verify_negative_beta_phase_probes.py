"""Replay rational sign probes for the two new negative-axis Beta windows."""

from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly
from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import spectral


def verify(order, parameter):
    """Select locations numerically, then certify signs at rational locations."""
    c = mp.mpf(parameter.numerator) / parameter.denominator
    v = mp.sqrt(1 + 1 / (4 * c)) + 1 / (2 * mp.sqrt(c))
    a = v * v
    b = 1 + a
    m = order + mp.mpf("0.5")

    def height(r):
        square_root = mp.sqrt(1 + 4 * a * r / (b * b))
        return (
            mp.log(r) + 2 - b * mp.log1p(1 / a)
            + b * (square_root - 1 - mp.log1p((square_root - 1) / 2))
        )

    right_limit = (min(mp.mpf("1.4"), height(a / 2))
                   if parameter >= 2 else mp.mpf(1))
    probes = []
    for index in range(1, order + 1):
        target = -mp.pi / mp.tan(index * mp.pi / m)
        if not -mp.log(16 * order) <= target <= right_limit:
            continue
        lower, upper = mp.mpf("1e-6"), mp.mpf(1)
        assert height(lower) < target < height(upper)
        for _ in range(195):
            middle = (lower + upper) / 2
            if height(middle) < target:
                lower = middle
            else:
                upper = middle
        radius = Fraction(mp.nstr((lower + upper) / 2, 55))
        assert not probes or radius > probes[-1][1]
        probes.append((index, radius, target >= 0))

    polynomial = arb_poly(fmpz_poly(spectral(order, parameter)))
    locations = [1 / (1 + radius) for _, radius, _ in probes]
    values = polynomial.evaluate(
        [arb(fmpq(point.numerator, point.denominator)) for point in locations],
        algorithm="iter",
    )
    for (index, _, _), value in zip(probes, values):
        # The normalized integer spectral recurrence has sign opposite to P.
        if not value * (-1)**index > 0:
            raise ArithmeticError(f"Sign not certified at N={order}, c={parameter}, j={index}")
    right_count = sum(right for _, _, right in probes)
    left_count = len(probes) - right_count
    print(f"N={order}, c={parameter}: {left_count} left and {right_count} right probes",
          flush=True)
    return left_count, right_count


if __name__ == "__main__":
    parameters = tuple(map(Fraction, ("1/100000000", "1/100", "1", "2",
                                     "1000000", "100000000000000000000")))
    with mp.workdps(105), ctx.workprec(32000):
        counts = [verify(order, parameter) for order in (400, 401)
                  for parameter in parameters]
    print("Total left and right:", *(sum(side) for side in zip(*counts)))
