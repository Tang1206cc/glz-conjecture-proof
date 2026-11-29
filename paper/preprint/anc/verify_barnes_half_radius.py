"""Outward-rounded constants for the Barnes proof with r <= a/2 and h >= 1."""

from fractions import Fraction

from flint import arb, ctx, fmpq


def exact(value):
    ratio = Fraction(value)
    return arb(fmpq(ratio.numerator, ratio.denominator))


def verify_constants():
    with ctx.workprec(160):
        pi = arb.pi()
        one = arb(1)
        half = exact("0.5")
        three_quarters = exact("0.75")
        m = exact("400.5")
        cosine = exact("0.30")
        rho_a = exact("2.33")
        rho_m = exact("2.01")

        a = exact("1.5")
        radius = three_quarters
        b = 1 + a
        shift = (1 + 4 * a * radius / b**2).sqrt() - 1
        height = radius.log() + 2 - b * (1 + 1 / a).log()
        height += b * (shift - (1 + shift / 2).log())
        assert height < exact("0.853")
        assert (1 + (pi / a)**2).sqrt() < rho_a
        assert 2 / (1 - (pi / (2 * m))**2 / 6) < rho_m
        assert 1 / (1 + pi**2).sqrt() > cosine
        assert rho_a / pi < three_quarters
        assert (rho_m * m)**2 / ((m - 1) * (m - 2)) < 5

        gamma = three_quarters * m / rho_a
        delta = (half.exp() + (-half).exp()) / 2
        assert delta / 24 < exact("0.048")
        assert delta / 6 < exact("0.19")
        assert (-half).exp() - half > exact("0.1")
        assert 1 - (-half).exp() > exact("0.39")
        local_even = exact("0.048") * 3 / (4 * arb(2).sqrt() *
                     (cosine / 2)**exact("2.5"))
        local_odd = exact("0.19")**2 * 15 / (16 * arb(2).sqrt() *
                    (5 * cosine / 12)**exact("3.5"))
        assert local_even < exact("2.922")
        assert local_odd < exact("34.657")
        tail_gaussian = 4 * (-cosine * gamma / 8).exp() / (cosine * (2*pi*gamma).sqrt())
        tail_action = 2 * (-cosine * gamma / 10).exp() / (
            exact("0.39") * cosine * (2*pi*gamma).sqrt()
        )
        action_error = exact("37.579") / gamma + tail_gaussian + tail_action
        assert action_error < exact("0.31")
        assert (3 / (2 * cosine)).sqrt() < 3
        assert 2 * one.exp() / (cosine * (2 * pi).sqrt()) < 8
        assert 8 / (m / rho_a).sqrt() < 1

        periodic_error = 2 / ((2*pi**2*three_quarters/(rho_a*rho_m)).exp() - 1)
        assert periodic_error < exact("0.09")
        assert (pi.atan() / 2).cos() > exact("0.80")
        assert (-pi.atan()).exp() > exact("0.28")
        assert exact("0.80") - exact("0.09") - exact("0.31") - exact("0.09")*exact("0.31") > exact("0.37")
        assert 1 - 16 / m > exact("0.96")
        gamma_tail = 7 * m**2 / ((m-1)*(m-2)) * (m/4).exp() * (arb(4)/3)**(-m+2)
        assert gamma_tail < exact("0.00001")
        assert exact("0.37") * exact("0.96") / 2 - exact("0.00001") > exact("0.17")
        assert exact("0.17") * exact("0.28") > exact("0.04")

        assert 2 - arb(2).sqrt() > exact("0.58")
        assert 2 + 4 / exact("0.58") < 9
        assert 9 * arb(3)**exact("0.25") / pi.sqrt() < 7
        assert 4 * 7 * arb(2).sqrt() < 50
        slow = 50 * (three_quarters**m + 5*three_quarters**(m-2))
        assert slow < exact("0.001")
        print("Gaussian error", action_error)
        print("periodic error", periodic_error)
        print("weighted Gamma left tail", gamma_tail)
        print("slow-wave relative error", slow)


if __name__ == "__main__":
    verify_constants()
