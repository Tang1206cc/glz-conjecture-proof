"""Check Gamma and Airy phase signs by exact integer spectral evaluation.

Floating point chooses test locations. Each location is rounded to an explicit
rational x before the sign is evaluated with integer arithmetic.
"""

import argparse
from fractions import Fraction
from math import acos, atan2, exp, log, pi, sin, sqrt


def differentiated_product(polynomial, shift):
    """Return the coefficients of s**shift * (s - 1) * polynomial'(s)."""
    result = [0] * (len(polynomial) + shift)
    for power, coefficient in enumerate(polynomial[1:], 1):
        result[power + shift - 1] -= power * coefficient
        result[power + shift] += power * coefficient
    return result


def spectral(order, parameter):
    """Return denominator(parameter)**N times f_N in s = 1/(1-x)."""
    numerator, denominator = parameter.numerator, parameter.denominator
    f = h = [0, 1]
    for _ in range(order):
        previous_f = f
        f = [denominator * coefficient for coefficient in differentiated_product(h, 2)]
        correction = differentiated_product(previous_f, 1)
        h = f.copy()
        for power, coefficient in enumerate(correction):
            h[power] += numerator * coefficient
    return f


def sign_at_x(polynomial, location):
    x = Fraction(location)
    if not (x < 0 or x > 1):
        raise ValueError("The sign normalization is for x<0 or x>1")
    s = 1 / (1 - x)
    value, weight = 0, 1
    for coefficient in reversed(polynomial):
        value = value * s.numerator + coefficient * weight
        weight *= s.denominator
    # f_N(s) = x*s**(2*N+1)*P_{N,c}(x), with x*s<0 in both intervals.
    return (value < 0) - (value > 0)


def bisect_phase(phase, lower, upper, target):
    if not phase(lower) < target < phase(upper):
        raise ArithmeticError("The requested phase lies outside the test interval")
    for _ in range(90):
        middle = (lower + upper) / 2
        if phase(middle) < target:
            lower = middle
        else:
            upper = middle
    return (lower + upper) / 2


def verify(order, parameter, full):
    polynomial = spectral(order, parameter)
    d, parity = divmod(order, 2)
    speed = sqrt(1 + 1 / (4 * parameter)) + 1 / (2 * sqrt(parameter))
    average_speed = (speed + 1 / speed) / 2
    lambda_plus = speed / sqrt(parameter)
    lambda_minus_magnitude = 1 / (speed * sqrt(parameter))
    transition = 1 + 1 / (4 * parameter)

    def check(location, expected, label):
        actual = sign_at_x(polynomial, location)
        if actual != expected:
            raise ArithmeticError(
                f"N={order}, c={parameter}, {label}: x={location!r}, "
                f"expected sign {expected}, got {actual}"
            )

    def negative_phase(r):
        root = sqrt(average_speed**2 + r)
        h = (
            2 * speed * root + log(r) + 1 - speed**2
            + (1 + speed**2) * log(speed / (average_speed + root))
        )
        return (order + 0.5) * atan2(pi, -h)

    def log_negative_phase(log_r):
        return negative_phase(exp(log_r))

    negative_indices = range(1, order + 1) if full else (
        order // 3, order // 2, order - 10, order - 2
    )
    previous_r = 0.0
    for j in negative_indices:
        log_r = bisect_phase(log_negative_phase, -order - 4, log(1e7), j * pi)
        r = exp(log_r)
        if r <= previous_r:
            raise ArithmeticError("Negative test points are not strictly ordered")
        check(-r, (-1) ** (j + 1), f"negative phase {j}")
        previous_r = r

    def imaginary_saddle_value(k):
        b = 2 * k / (lambda_plus + lambda_minus_magnitude)
        return b * (
            (lambda_plus - lambda_minus_magnitude) * (1 - log(b))
            - lambda_plus * log(lambda_plus)
            + lambda_minus_magnitude * log(lambda_minus_magnitude)
        )

    def positive_phase(k):
        beta = acos(k)
        real = 2 * (sin(beta) - k * beta)
        return (order + 0.5) * atan2(imaginary_saddle_value(k), real) - parity * pi / 2

    positive_indices = range(1, d) if full else (
        d // 3, d // 2, d - 10, d - 2, d - 1
    )
    previous_x = float("inf")
    for j in positive_indices:
        k = bisect_phase(positive_phase, 1e-10, 1.0, j * pi)
        x = transition / k**2
        if not transition < x < previous_x:
            raise ArithmeticError("Positive test points are not strictly ordered")
        check(x, (-1) ** (d + j), f"positive phase {j}")
        previous_x = x

    def negative_airy_coordinate(k):
        return -2 * (1 - k) * ((order + 1) / imaginary_saddle_value(k)) ** (2 / 3)

    check(transition, 1, "Airy turning point")
    for j in (1, 2, 3):
        mu = ((j + 0.25) * pi * 1.5) ** (2 / 3)
        k = bisect_phase(negative_airy_coordinate, 0.5, 1.0, -mu)
        check(transition / k**2, (-1) ** j, f"Airy checkpoint {j}")


def verify_small_parameter(order, parameter):
    """Bracket d distinct positive-branch roots using the retained Gamma amplitude."""
    from mpmath import mp

    polynomial = spectral(order, parameter)
    d, parity = divmod(order, 2)
    with mp.workdps(30):
        c = mp.mpf(parameter.numerator) / parameter.denominator
        transition = 1 + 1 / (4 * c)
        sigma = 1 / mp.sqrt(1 + 4 * c)
        turning_value = (
            2 * sigma - (1 + sigma) * mp.log(1 + sigma)
            + (1 - sigma) * mp.log(1 - sigma)
        )

        def modified_phase(nu):
            beta = mp.acos(nu)
            real = 2 * (mp.sin(beta) - nu * beta)
            imaginary = nu * (turning_value - 2 * sigma * mp.log(nu))
            saddle = mp.mpc(real, imaginary)
            q = (order + 1) / (d * saddle)
            z = mp.j * d * nu * (1 - sigma) * q
            amplitude_phase = (
                mp.arg(z) / 2 + mp.im(z * (mp.log(z) - 1) - mp.loggamma(1 + z))
            )
            return (order + mp.mpf("0.5")) * mp.arg(saddle) - amplitude_phase

        previous_x = float("inf")
        for j in range(1, d):
            nu = bisect_phase(
                modified_phase, 1e-12, 1.0, mp.pi * (j + parity / 2)
            )
            x = float(transition / nu**2)
            if not float(transition) < x < previous_x:
                raise ArithmeticError("Adjusted positive test points are not ordered")
            if sign_at_x(polynomial, x) != (-1) ** (d + j):
                raise ArithmeticError(f"N={order}, c={parameter}, positive index {j}")
            previous_x = x
    exact_transition = 1 + 1 / (4 * parameter)
    if sign_at_x(polynomial, exact_transition) != 1:
        raise ArithmeticError(f"N={order}, c={parameter}, turning point")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--full", action="store_true",
                       help="replay every sign interval and exhaust each degree")
    modes.add_argument("--small", action="store_true",
                       help="bracket d positive-branch roots for small rational c")
    args = parser.parse_args()
    if args.small:
        for n in (99, 100, 199, 200):
            for c in (Fraction(1, 10), Fraction(1, 1000), Fraction(1, 10**8)):
                verify_small_parameter(n, c)
                print(f"N={n}, c={c}: {n // 2} distinct positive roots bracketed.", flush=True)
    else:
        for n in (99, 100, 199, 200, 399, 400):
            for c in (1, 4):
                verify(n, c, args.full)
                if args.full:
                    print(f"N={n}, c={c}: all {n - 1 + n // 2} roots bracketed.", flush=True)
        if not args.full:
            print("12 cases passed, with 4 negative, 5 positive, and 4 Airy signs each.")
