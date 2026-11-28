"""Check the complex beta inverse barrier and the 2 <= a <= 4 sign window."""

from flint import arb, ctx


def boundary_height(a):
    a = arb(a)
    r = a / 2
    b = 1 + a
    v = (1 + 4 * a * r / b**2).sqrt()
    return r.log() + 2 + b * (a / b).log() + b * (v - 1 - ((1 + v) / 2).log())


def verify():
    pi = arb.pi()
    g, ray = arb("1.132"), arb("1.13")
    z0 = g / (1 + (1 + g**2).sqrt())
    f_peak = (g * z0).exp() * (1 - z0**2)
    assert (-g).exp() * arb(21).sqrt() > f_peak
    assert ray.tan() > arb(3).sqrt()
    cells = 2000
    for index in range(cells):
        angle = (pi * index / (3 * cells)).union(pi * (index + 1) / (3 * cells))
        x = 2 * angle.cos()
        y = 2 * angle.sin()
        phase = pi - 2 * angle - ((2 * angle).sin() / (4 - (2 * angle).cos())).atan()
        rate = f_peak.log() - (25 - 4 * x**2).log() / 2 + g * x
        assert phase + g * y - ray.tan() * rate > arb("0.06")
        assert 2 * pi - phase - g * y - ray.tan() * rate > arb("0.06")
    print("All 2,000 inverse-barrier cells passed")

    gamma = (1 + g**2).sqrt() - g
    first = (1 + gamma**2) / 2
    assert first * arb("0.36") > arb("0.205")
    assert (gamma / first).sqrt() > arb("0.813")
    assert 1 + (1 + g**2).sqrt() - 2 * g > arb("0.246")
    assert (2 * g).exp() * (5 * g**2 + 8 * g + 2) < 169
    assert 1 - (-ray.cos()).exp() > arb("0.347")
    assert 2 * arb(5).sqrt() * (169 / arb("0.694")).sqrt() / arb("0.246") / arb("0.813") < 350
    radius = arb("0.205")
    assert 11 / (radius**2 * (1 - arb("0.12") / radius)) < 632
    for bound, hmax, rate, scale, bmin in (
        (3, "2.262", "0.48", 154, 3),
        (4, "2.992", "0.35", 184, 4),
    ):
        h = arb(hmax)
        assert boundary_height(bound) < h
        rho = (h**2 + pi**2).sqrt()
        theta = pi / 2 + (h / pi).atan()
        assert (theta - ray).cos() > arb(rate)
        assert arb(bmin) * arb("400.5") / (2 * rho) > scale
        u, z, t = arb(rate), arb(scale), arb("0.12")
        error = (
            arb("0.25") / (u**arb("1.5") * z)
            + 474 / (u**arb("2.5") * z**2)
            + 351 * (-u * z * t).exp() / (pi.sqrt() * u * (z * t).sqrt())
        )
        assert error < arb("0.26")
        print(f"a <= {bound}: normalized Beta error < {error}")
    assert 1 / (12 * arb("1.17").cos()**3) < arb("1.5")


if __name__ == "__main__":
    with ctx.workprec(128):
        verify()
