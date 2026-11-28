"""Certify four Airy turning signs for all integer m >= 365 and c > 0."""

from fractions import Fraction
from math import comb

from flint import arb, ctx


ctx.prec = 128
PI = arb.pi()
SQRT_TWO = arb(2).sqrt()


def exponent_power(base, exponent):
    exponent = Fraction(exponent)
    return arb(base) ** (arb(exponent.numerator) / exponent.denominator)


def gamma_moment_upper(minimum_m, exponent):
    """A bound for E[U**exponent] for integer m >= minimum_m."""
    exponent = Fraction(exponent)
    if 0 <= exponent <= 1:
        return arb(1)
    argument = minimum_m + arb(exponent.numerator) / exponent.denominator
    return (
        exponent_power(minimum_m, -exponent)
        * argument.gamma() / arb(minimum_m).gamma()
    ).upper()


def kernel_bound(moment, mu, gamma_max, beta_max, nu_min, b_max, minimum_m):
    """The normalized Bessel–Airy discrepancy bound from the contour."""
    gamma_squared = gamma_max**2
    beta_cosh = beta_max.cosh()
    exponents = (Fraction(-1), Fraction(-1, 2))
    error = gamma_squared * beta_cosh * b_max**6 / 360 * sum(
        moment(p + 2) for p in exponents
    )
    eta = arb(1) / 8
    decay = 4 / PI * (1 - beta_max**2 / 6) - eta
    central = (
        gamma_squared * SQRT_TWO / 60 * beta_cosh
        * (gamma_squared / (eta * mu.sqrt())).exp()
    )
    lower_tail = (arb(1) / 2).exp() / 2
    for k in range(6):
        gaussian_order = Fraction(k + 1, 2)
        powers = [p + Fraction(5 - k, 3) - Fraction(k + 1, 6) for p in exponents]
        factor = (
            comb(5, k) * b_max**(5 - k) * exponent_power(2, Fraction(k, 2))
            * (arb(k + 1) / 2).gamma() / 2
        )
        error += (
            central * factor / exponent_power(decay * mu.sqrt(), gaussian_order)
            * sum(moment(p) for p in powers)
        )
        error += (
            gamma_squared * SQRT_TWO / 12 * factor * lower_tail**minimum_m
            / exponent_power(arb(3) / 4 * mu.sqrt(), gaussian_order)
            * sum(exponent_power(2, -p) * moment(p) for p in powers)
        )

    height = PI / 2 - beta_max
    weight_powers = (Fraction(-1, 3), Fraction(1, 6))
    error += (
        SQRT_TWO * (arb(5) / 3).gamma()
        * exponent_power(arb(3) / 2, Fraction(5, 3)) / 3
        * (gamma_max / height)**4
        * sum(moment(p - Fraction(4, 3)) for p in weight_powers)
    )
    error += (
        gamma_max**5 / (4 * nu_min**2 * height)
        * sum(moment(p - Fraction(5, 3)) for p in weight_powers)
    )
    return error / PI


def reflection_bound(moment, w_max, nu_min, minimum_m):
    k_min = PI * nu_min / SQRT_TWO
    k_max = (w_max + PI) / SQRT_TWO
    ratio = SQRT_TWO * w_max / (w_max + PI * nu_min)
    assert ratio < 1 and 1 / (3 * arb(minimum_m)) + ratio.log() < 0
    weighted_moments = arb(0)
    for power, coefficient in (
        (Fraction(0), arb(4)), (Fraction(1, 3), arb(2)), (Fraction(1), 1 / nu_min)
    ):
        weighted_moments += (
            coefficient * exponent_power(k_max / minimum_m, power)
            * (moment(-power) + ratio.sqrt() * moment(Fraction(1, 2) - power))
        )
    return (
        4 / PI * exponent_power(arb(minimum_m) / k_min, Fraction(1, 3))
        * exponent_power(ratio, Fraction(minimum_m) - Fraction(1, 3))
        * weighted_moments
    )


def certify(minimum_m, index):
    root = arb.airy_ai_zero(index + 1, derivative=1)
    mu = -root
    amplitude = root.airy_ai()
    assert (-1)**index * amplitude > 0
    w_max = (
        arb("0.614") + mu * exponent_power(minimum_m, Fraction(-2, 3))
    ).upper()
    assert w_max < 1
    gamma_max = exponent_power(w_max / minimum_m, Fraction(1, 3))
    nu_min = 1 - mu * gamma_max**2 / 2
    assert nu_min > arb(1) / 2
    beta_max = nu_min.acos()
    b_max = mu.sqrt() / (1 - beta_max**2 / 24)
    phase_scale = 2 * exponent_power(mu, Fraction(3, 2)) / 3
    phase_upper = phase_scale / (1 - beta_max**2 / 24)**3
    phase_lower = (
        phase_scale * (1 - 1 / (2 * arb(minimum_m))) * (1 - beta_max**2 / 10)
        - phase_upper**3 / (3 * minimum_m**2)
    )
    phase_target = PI * (arb(index) + arb(1) / 4)
    assert phase_lower > phase_target - PI / 2
    assert phase_upper < phase_target + PI / 2

    def moment(power):
        return gamma_moment_upper(minimum_m, power)

    kernel = kernel_bound(moment, mu, gamma_max, beta_max, nu_min, b_max, minimum_m)
    cubic = (
        3 + arb(6) / minimum_m + 6 * moment(-1)
        + (3 + arb(2) / minimum_m) * moment(-2)
    ).sqrt() / exponent_power(minimum_m, Fraction(3, 2))
    mixture = arb(2) / 15 * mu**3 * (1 / arb(minimum_m) + cubic)
    reflection = reflection_bound(moment, w_max, nu_min, minimum_m)
    amplitude_floor = 1 - (
        1 + 2 * moment(Fraction(-4, 3)) + moment(Fraction(-8, 3))
    ).sqrt() / (3 * arb(minimum_m).sqrt())
    main = abs(amplitude) * amplitude_floor
    error = kernel + mixture + reflection
    assert main > error, (minimum_m, index, main, error)
    return main, error, phase_lower, phase_upper


if __name__ == "__main__":
    assert 2 - 2 * arb(2).log() < arb("0.614")
    ai_zero, ai_derivative_zero, _, _ = arb(0).airy()
    assert (
        (ai_zero**2 + ai_derivative_zero**2) * (arb(1) / 2).exp() < arb(9) / 25
    )
    for index in range(1, 5):
        main, error, phase_lower, phase_upper = certify(365, index)
        print(
            f"probe {index}: main >= {main.lower().str(8)}, error <= {error.upper().str(8)}, "
            f"phase gap in [{phase_lower.lower().str(8)}, {phase_upper.upper().str(8)}]"
        )
