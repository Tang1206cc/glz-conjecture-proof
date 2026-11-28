"""Check the positive-root phase brackets at both parities of the new threshold."""

from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, arb_poly, ctx, fmpq, fmpz_poly
from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第九轮"))
from verify_gamma_phase_signs import spectral


def bisect_increasing(function, target):
    lower = mp.mpf("1e-35")
    upper = 1 - mp.mpf("1e-55")
    if not function(lower) < target < function(upper):
        raise ArithmeticError("A target lies outside the phase interval")
    for _ in range(170):
        middle = (lower + upper) / 2
        if function(middle) < target:
            lower = middle
        else:
            upper = middle
    return (lower + upper) / 2


def verify(order, parameter, airy_probes):
    """Only strict signs at the selected rational points enter the check."""
    degree, parity = divmod(order, 2)
    c = mp.mpf(parameter.numerator) / parameter.denominator
    sigma = 1 / mp.sqrt(1 + 4 * c)
    turning_w = (
        2 * sigma - (1 + sigma) * mp.log1p(sigma)
        + (1 - sigma) * mp.log1p(-sigma)
    )
    turning_x = 1 + 1 / (4 * parameter)
    real_turning_x = mp.mpf(turning_x.numerator) / turning_x.denominator

    def imaginary_part(nu):
        return nu * (turning_w - 2 * sigma * mp.log(nu))

    def phase(nu):
        beta = mp.acos(nu)
        real_part = 2 * (mp.sin(beta) - nu * beta)
        return (order + mp.mpf("0.5")) * mp.atan2(imaginary_part(nu), real_part)

    def minus_mu(nu):
        return -2 * (1 - nu) * ((order + 1) / imaginary_part(nu))**(mp.mpf(2) / 3)

    def rational_point(nu):
        return Fraction(mp.nstr(real_turning_x / nu**2, 53))

    locations = [turning_x]
    expected = [1]
    for index, mu in enumerate(airy_probes, 1):
        locations.append(rational_point(bisect_increasing(minus_mu, -mu)))
        expected.append((-1)**index)
    for index in range(degree - 5, 0, -1):
        nu = bisect_increasing(phase, mp.pi * (index + parity / 2))
        locations.append(rational_point(nu))
        expected.append((-1)**(degree + index))
    locations.append(128 * locations[-1])
    expected.append((-1)**degree)

    if (len(locations) != degree + 1
            or any(a >= b for a, b in zip(locations, locations[1:]))
            or any(a != -b for a, b in zip(expected, expected[1:]))):
        raise ArithmeticError(f"Invalid ordering at N={order}, c={parameter}")

    integer_polynomial = fmpz_poly(spectral(order, parameter))
    with ctx.workprec(8192):
        polynomial = arb_poly(integer_polynomial)
        reciprocal_points = [1 / (1 - location) for location in locations]
        samples = [arb(fmpq(point.numerator, point.denominator))
                   for point in reciprocal_points]
        values = polynomial.evaluate(samples, algorithm="iter")
        for index, (value, sign) in enumerate(zip(values, expected)):
            # The exact polynomial in s=1/(1-x) has the opposite sign to P.
            if not value * sign < 0:
                raise ArithmeticError(f"Uncertified sign at N={order}, c={parameter}, point={index}")

    print(f"N={order}, c={parameter}: {degree} roots in positive sign brackets", flush=True)


if __name__ == "__main__":
    with mp.workdps(72):
        airy_probes = tuple(
            mp.findroot(lambda z: mp.airyai(-z, 1), mp.mpf(seed))
            for seed in ("3.25", "4.82", "6.16", "7.37")
        )
        parameters = tuple(map(Fraction, ("1/100000000", "1/100", "1", "1000000")))
        for order in (364, 365):
            for parameter in parameters:
                verify(order, parameter, airy_probes)
