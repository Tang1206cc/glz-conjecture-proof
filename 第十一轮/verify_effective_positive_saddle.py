"""Verify numerical inequalities in the effective positive-axis saddle bounds."""

from flint import arb, ctx


ctx.prec = 128
PI = arb.pi()
M = arb(365)
HALF = arb(1) / 2


def check_near_turn():
    nu = HALF.cos()
    r_turn = 2 * (HALF.sin() - HALF * nu)
    assert nu > arb("0.87")
    assert r_turn > arb("0.08")
    assert (arb("0.614") + 2 * (1 - nu)) < arb("0.874")
    assert (arb("0.874")**2 + (arb(1) / 12)**2).sqrt() < arb("0.9")
    sigma = arb(19) / 20
    w_star = 2 * sigma - (1 + sigma) * (1 + sigma).log() + (1 - sigma) * (1 - sigma).log()
    assert w_star > arb("0.44")
    assert ((arb(1) / 12) / (arb("0.87") * arb("0.44"))).exp() - 1 < arb("0.25")
    assert M * arb("0.87") / (20 * 2 * arb("0.9") * arb("1.4")) > arb("6.3")
    assert (1 / (2 * arb("6.3"))).exp() - 1 < arb("0.084")
    assert ((arb(1) / 2).exp() / 2)**365 < arb("1e-30")
    assert (1 - 1 / M.sqrt()) / arb("1.4").sqrt() > arb("0.79")
    assert 1 + 1 / (2 * M.sqrt()) < arb("1.03")
    assert (PI / 2).exp() * (1 + 1 / (2 * M.sqrt())) < 5
    assert HALF.cosh() * (arb(1) / 48 + arb(1) / 3) < arb("0.4")
    assert arb("0.4") / (1 + arb("0.6").sqrt()) < arb("0.23")
    assert 3 * (HALF**2 / 24 + arb(5) / 72) < arb("0.24")
    r = arb("0.75")
    x = HALF / r
    assert arb("0.23") / r**5 * (5 / (1 - x**2) + 2*x**2 / (1-x**2)**2) < 12
    assert PI / 4 + HALF / 2 < PI / 2
    assert ((PI + HALF) / 2).sin() > (PI + HALF) / 4

    lam = arb(23)
    t0 = lam / (4 * M)
    tail = (1 + t0)**(-364)
    factor = M / (M - 1) / (PI * lam).sqrt() * tail
    assert 2 * factor < arb("0.002")
    assert 100 * factor < arb("0.05")
    jacobian = arb("0.24") * M / (2 * lam * (M - arb(3)/2))
    jacobian += 36 * M**2 / (4 * lam**2 * (M - arb(3)/2) * (M - arb(5)/2))
    assert arb("1.25") * arb("1.03") * jacobian < arb("0.04")
    phase_target = arb("5.25") * PI
    small_angle = phase_target / (M - HALF)
    assert arb(23)/16 * phase_target * (1 - small_angle**2/6) > 23
    assert (M-HALF) * (r_turn / arb("0.874")).atan() > phase_target
    print("Near-turn constants and Gaussian–Airy overlap verified.")


def check_far_from_turn():
    for index in range(500, 1571):
        lower = arb(index) / 1000
        upper = arb(index + 1) / 1000
        beta_cot = lower * lower.cos() / lower.sin()
        assert upper.cosh() * (upper**2 / 12 + beta_cot / 3) < arb("0.55"), index
    assert arb("0.55") / (1 + arb("0.45").sqrt()) < arb("0.33")
    assert 3 * ((PI/2)**2 / 24 + arb(5) / 72) < arb("0.52")
    r = arb("0.65")
    x = HALF / r
    assert arb("0.33") / r**5 * (5 / (1 - x**2) + 2*x**2 / (1-x**2)**2) < 56
    assert (3*PI/4).sin() > 3*PI/14
    assert arb("0.4") * arb("1.55").sqrt() < HALF

    assert M * (arb(5)/6) / (arb("0.614")*8 + 2 + arb(2)/3) > 40
    assert M * (2/PI) / (arb("0.614") + 1 + arb(2)/3) > 40
    assert 2 * ((arb("0.614")-2)/2).exp() < arb("1.01")
    assert ((arb(1)/4) * (arb("0.614") + 2*arb(4).log())) < arb("0.85")
    assert 2 * ((arb(15)/16).sqrt() - ((arb(1)/4).acos())/4) > arb("1.2")
    assert (1 + (PI / (2*arb("3.1")))**2).sqrt() > arb("1.1")
    assert 1 + arb(2).sqrt() < 3

    lam = arb(40)
    t0 = lam/(4*M)
    base = (PI*lam).sqrt()
    assert 2/base * M/(M-1) * (1+t0)**(-364) < arb("0.001")
    assert (3*PI/8).cos() * (1 - 3/(2*(M-arb(3)/2)) - arb("0.001")) > arb("0.37")
    assert (M/(M-4)).sqrt() < arb("1.01")
    moments = arb("0.52") * M/(2*lam*(M-arb(9)/2))
    moments += 56*3*M**2/(4*lam**2*(M-arb(9)/2)*(M-arb(11)/2))
    assert arb("1.01") * moments < arb("0.035")
    assert 62/base * M/(M-4) * (1+t0)**(-361) < arb("0.001")
    assert (M/((M-3)/2)).sqrt() < 2
    reflected_factor = 5*arb("4.63")*2 + 310/base*M/((M-3)/2)
    assert reflected_factor < 110 and 110*arb("1.1")**(-182) < arb("0.001")
    print("Far-region inverse, amplitude, and reflection constants verified.")


if __name__ == "__main__":
    check_near_turn()
    check_far_from_turn()
