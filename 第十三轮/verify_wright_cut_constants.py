"""Replay the numerical bounds in the independent Wright-cut proof."""

from flint import arb, ctx

ctx.prec = 128
PI = arb.pi()


def verify_geometry():
    sqrt2 = arb(2).sqrt()
    assert sqrt2 - 1 - ((1 + sqrt2) / 2).log() < arb(".227")
    assert arb(".227") + (arb(16).log() + arb("1.227")) / 64 < arb(".29")
    assert (arb(".29") ** 2 + (PI / 64) ** 2).sqrt() < arb(".295")
    assert (arb(".33") ** 2 + (PI / 64) ** 2).sqrt() < arb(".334")
    assert (1 + arb(".08") / (arb(".29") + PI**2 / 192)).sqrt() > arb("1.11")
    assert PI**2 / (2 * (3 + arb("2.56"))) < arb(".9")
    assert arb(".11") * (9 + PI**2).sqrt() > arb(".47")
    assert (1 + (PI / 3) ** 2).sqrt() < arb("1.45")


def verify_density_and_tail():
    assert arb("1.26") * arb(".24").exp() < arb(21).sqrt() / arb(1).exp()
    assert PI - arb(3).sqrt() > arb(".5")
    assert (2 * arb(3).sqrt() / 3).atan() > arb(".5")
    assert arb("-.90").exp() > arb(".406")
    assert 2 / PI * arb("-.45").exp() > arb(".405")
    assert 64 * arb(".405") / 65 > arb(".39")
    assert (arb(64) / 65 / arb(2).sqrt()).sqrt() > arb(".83")
    beta_bound = 2 * arb(5).sqrt()
    beta_bound /= (arb(2).sqrt() - 1) * (arb(".78") / 111).sqrt() * arb(".83")
    assert beta_bound < 180

    x = arb(".55")
    assert x.sinh() / x - 1 < arb(".052")
    assert (x * x.cosh() - x.sinh()) / x**3 < arb(".37")
    assert (x.sinh() / x - 1) / x**2 < arb(".18")
    assert (arb(".37") + arb(".18")) / (4 * arb(".948")) < arb(".15")
    assert 180 * (1 + arb(".165") * arb(".165").exp()) < 220

    radius = arb(".04")
    cauchy_radius = arb(".21")
    tail = (1 - radius / cauchy_radius) ** -2 - 1
    derivative = arb(".25") + 33 * tail / (8 * cauchy_radius)
    assert derivative < arb("10.59")
    assert (1 + radius * radius.exp()) * derivative + radius.exp() < 13

    assert (
        2000 * (arb("-.08") * 64 + arb(".75")).exp() * (1 + arb(64) / 63) < 60
    )


def verify_projection_and_errors():
    n = arb(421)
    m = n - arb(".5")
    ratio = (arb(1).exp() / arb(2).sqrt()) * (1 + PI**2 / 9)
    ratio *= (3 / n).sqrt() * n / (n - 1)
    assert ratio < arb(".342")
    assert ((PI / 3).atan() / 2).cos() - PI / 6 * arb("1.342") > arb(".20")
    assert ((PI / 5).atan() / 2).cos() - PI / 5 > arb(".30")
    assert 65 * (arb(".33") + PI**2 / 192) / n < arb(".06")
    assert 2 * 10**5 * PI * 4 * n * arb("1.11") ** -420 < arb("1e-9")

    slow_rate_ratio = arb(".095")
    assert arb(".295") / PI < slow_rate_ratio
    slow = slow_rate_ratio**m
    slow += 9 * n**2 * slow_rate_ratio ** (m - 2) / ((m - 1) * (m - 2))
    assert 120000 / (2 * PI).sqrt() * PI * 3 * n.sqrt() * slow < arb("1e-9")


if __name__ == "__main__":
    verify_geometry()
    verify_density_and_tail()
    verify_projection_and_errors()
    print("All residual Wright-cut constant inequalities passed.")
