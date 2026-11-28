"""Compare labelled Leibniz histories and the spectral-line differential recurrence."""

from collections import Counter
from functools import cache
from fractions import Fraction
from flint import fmpz_poly

s = fmpz_poly([0, 1])


def D(polynomial):
    return s * (s - 1) * polynomial.derivative()


def direct_value(weights, z):
    previous, current = fmpz_poly([]), s
    for weight in [0, *weights]:
        previous, current = current, s * (
            D(current) + weight * D(D(previous))
        )
    return -int(current(-z))


@cache
def histories(n):
    terms = Counter()

    def grow(step, factors):
        if step > n:
            powers = sum(is_z for is_z, _ in factors)
            available = frozenset(
                time for _, time in factors if time is not None and time < n
            )
            terms[powers, len(factors) - powers, available] += 1
            return
        births = ((True, None), (False, None), (True, step))
        for i in range(len(factors)):
            grow(step + 1, factors[:i] + factors[i + 1:] + births)

    grow(1, ((True, None),))
    return terms


def path_determinant(weights, available, z):
    before, current = Fraction(1), Fraction(1)
    for edge, weight in enumerate(weights, 1):
        addition = Fraction(weight, z) * before if edge in available else 0
        before, current = current, current - addition
    return current


def expansion(weights, z):
    n = len(weights) + 1
    return sum(
        count * z**a * (z + 1)**b * path_determinant(weights, available, z)
        for (a, b, available), count in histories(n).items()
    )


if __name__ == "__main__":
    comparisons = 0
    for n in range(1, 7):
        for weights in ([0] * (n - 1), [1] * (n - 1),
                        [j * (j % 3) for j in range(1, n)]):
            for z in (1, 2, 4, 11):
                assert direct_value(weights, z) == expansion(weights, z)
                comparisons += 1
    for weights, z in [([4], 4), ([1, 4], 5)]:
        edges = range(1, len(weights) + 1)
        assert path_determinant(weights, edges, z) == 0
        assert expansion(weights, z) == direct_value(weights, z) > 0
    print(f"Exact path expansions: {comparisons}. Strict spectral endpoints: 2.")
