"""Check uniform scalar margins and replay representative residual root counts."""

import argparse
from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, ctx, fmpq
from mpmath import mp


def verify_constants():
    with ctx.workprec(160):
        def r(decimal):
            value = Fraction(decimal)
            return arb(fmpq(value.numerator, value.denominator))

        pi = arb.pi()
        m = r("400.5")
        rho_over_a = r(".313")
        rho_over_m = r("2.01")
        cosine = r(".69")
        angle = r(".81")
        lam = r(319)

        assert ((16 + arb(16).log() + 1)**2 + pi**2).sqrt() / 64 < rho_over_a
        assert 3 / (9 + pi**2).sqrt() > cosine
        assert (pi / 3).atan() < angle
        assert 2 / (1 - (pi / (2 * m))**2 / 6) < rho_over_m
        assert m / (4 * rho_over_a) > lam
        assert pi**2 / (rho_over_a * rho_over_m) > r("15.6")
        q = (-r("15.6")).exp()
        assert 2 * q / (1 - q) < r("0.000001")

        half = r(".5")
        assert 2 * (half.exp() - 1 - half - half**2 / 2) / half**3 < r(".43")
        assert 2 * ((-half).exp() - 1 + half) > r(".21")
        assert 2 * (1 - (-half).exp()) > r(".78")
        scale = (pi * lam).sqrt()
        error = (
            r(".43") / ((r("5/6") * cosine)**2 * scale)
            + 2 * (-cosine * lam / 4).exp() / (cosine * scale)
            + 2 * (-r(".21") * cosine * lam).exp() / (r(".78") * cosine * scale)
        )
        assert error < r(".05")
        assert 1 / (r("5/6") * cosine).sqrt() < 2
        assert 2 / (r(".78") * cosine * pi.sqrt()) < 3
        assert 3 / (m / (2 * rho_over_a)).sqrt() < 1
        assert (angle / 2).cos() > r(".91")
        assert (-angle).exp() > r(".44")
        assert r(".91") - r(".05") - r("0.000001") * r("1.05") > r(".85")
        assert 8 * m**3 / ((m - 1) * (m - 2) * (m - 3)) < 9
        tail = 81 * (m / 2).exp() / (2**m)
        assert r(".85") / 2 * (1 - 4 / m) - tail > r(".41")
        assert r(".41") * r(".44") > r(".18")

        assert 6 * (arb(2)**r("1/4")) / pi.sqrt() < 5
        assert rho_over_a / pi < r(".1")
        assert (rho_over_m * m)**2 / ((m - 1) * (m - 2)) < 5
        assert 1800 * (r(".1")**m + 5 * r(".1")**(m - 2)) < r(".001")
    print("All uniform scalar inequalities passed at their extremal bounds.", flush=True)


def verify_connection():
    """These checks are diagnostic. The proof derives the exact algebra independently."""
    with mp.workdps(95):
        for a, r, w in (
            (64, 8, mp.mpc(".08", "-.19")),
            (65, 12, mp.mpc(".14", "-.13")),
            (128, 22, mp.mpc(0, "-.11")),
        ):
            b = 1 + a

            def lindelof(scale, z):
                coeff = (scale * r)**z * z**(2 * z)
                coeff *= mp.gamma(1 + scale*z) / (
                    mp.gamma(1+z) * mp.gamma(1+(1+scale)*z)
                )
                coeff *= mp.hyp0f1(1 + (1+scale)*z, scale*r*z*z)
                return mp.pi * coeff / mp.sin(mp.pi*z)

            def stirling(z):
                return mp.gamma(1 + z) / (mp.sqrt(2 * mp.pi * z)*(z/mp.e)**z)

            h = mp.log(r) + 2 - b * mp.log1p(mp.mpf(1)/a)
            delta = 4*a*r / (b * (b + mp.sqrt(b*b + 4*a*r)))
            h += b * (delta - mp.log1p(delta / 2))
            action = mp.sqrt(b*b + 4*a*r) - b * mp.asinh(b / (2*mp.sqrt(a*r)))
            j = 2 * mp.besselk(b*w, 2*w*mp.sqrt(a*r)) * mp.exp(action*w)
            q = mp.expm1(-2j*mp.pi*b*w) / mp.expm1(-2j*mp.pi*a*w)
            original = lindelof(a, -w) + mp.exp(-2j*mp.pi*w)*a*lindelof(1/mp.mpf(a), a*w)
            split = -mp.sqrt(a) * mp.exp(-(h+1j*mp.pi)*w) * q
            split *= stirling(w)/stirling(a*w)*j
            assert abs(original/split - 1) < mp.mpf("1e-70")
    print("Barnes connection replay matched at three parameters.", flush=True)


def verify_root_counts():
    workspace = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(workspace / "第十二轮"))
    from verify_negative_phase_full_range import verify as verify_negative

    sys.path.insert(0, str(workspace / "第十一轮"))
    from verify_positive_phase_brackets import verify as verify_positive

    parameters = tuple(map(Fraction, (65, 128, 1000, 100000, 10000000)))
    with mp.workdps(105), ctx.workprec(8192):
        airy_probes = tuple(
            mp.findroot(lambda z: mp.airyai(-z, 1), mp.mpf(seed))
            for seed in ("3.25", "4.82", "6.16", "7.37")
        )
        count = 0
        for order in (400, 401):
            for a in parameters:
                count += verify_negative(order, a)
                verify_positive(order, a/(a - 1)**2, airy_probes)
                count += order // 2
        print(f"{count} certified disjoint root brackets.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-counts", action="store_true")
    args = parser.parse_args()
    verify_constants()
    verify_connection()
    if args.root_counts:
        verify_root_counts()
