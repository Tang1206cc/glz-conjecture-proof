"""Replay rational Sturm counts at the strengthened large and small c bounds."""

import argparse
from pathlib import Path
import sys

from flint import fmpq, fmpq_poly

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第十轮"))
from verify_small_positive_c_window import sturm, variations


def harmonic_numbers(through):
    numbers = [fmpq(0)]
    for n in range(1, through + 1):
        numbers.append(numbers[-1] + fmpq(1, n))
    return numbers


def verify(order, parameter, harmonics):
    s = fmpq_poly([0, 1])
    v = s * (s - 1)
    f = h = pure = s
    first = second = inverse_squares = fmpq(0)
    for n in range(1, order + 1):
        updated = s * v * h.derivative()
        h = updated + parameter * v * f.derivative()
        f = updated
        pure = s * v * pure.derivative()
        first, second = (
            1 + fmpq(n + 1, n) * first,
            fmpq(n + 1, n) * first + fmpq(n + 2, n) * second,
        )
        inverse_squares = 1 + fmpq(n + 2, n) * inverse_squares + (harmonics[n] - 1)**2
    assert -pure[order + 2] / pure[order + 1] == first
    assert pure[order + 3] / pure[order + 1] == second
    assert first**2 - 2 * second == inverse_squares

    positive_x_roots = order // 2
    fixed = s**(order + 1 - positive_x_roots) * (s - 1)
    reduced, remainder = divmod(f, fixed)
    assert not remainder and reduced(0) and reduced(1)
    chain = sturm(reduced)
    at_negative_inf = variations(entry.leading_coefficient() * (-1)**entry.degree()
                                 for entry in chain)
    at_zero = variations(entry(0) for entry in chain)
    at_one = variations(entry(1) for entry in chain)
    assert at_negative_inf - at_zero == positive_x_roots
    assert at_zero - at_one == order - 1
    assert reduced.degree() == order - 1 + positive_x_roots


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=33,
                        help="check both thresholds from N=2 through this order")
    parser.add_argument("--small-only", type=int, nargs="*", default=[64, 65],
                        help="additional orders to check at the small threshold")
    args = parser.parse_args()
    if args.through < 2 or any(order < 2 for order in args.small_only):
        parser.error("every order must be at least 2")

    harmonics = harmonic_numbers(1 + max([args.through, *args.small_only]))
    for n in range(2, args.through + 1):
        small = 1 / ((15 if n >= 64 else 24) * n * n * harmonics[n + 1])
        large = (64 if n % 2 else 30) * n**3
        verify(n, small, harmonics)
        verify(n, large, harmonics)
    print(f"Exact Sturm and pure inverse moments passed on both boundaries through N={args.through}",
          flush=True)

    for n in args.small_only:
        small = 1 / ((15 if n >= 64 else 24) * n * n * harmonics[n + 1])
        verify(n, small, harmonics)
        print(f"Exact Sturm and pure inverse moments passed at the small boundary for N={n}",
              flush=True)
