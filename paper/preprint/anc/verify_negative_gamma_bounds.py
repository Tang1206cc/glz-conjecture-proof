"""Reproduce the numerical inequalities used in the exact negative Gamma proofs."""

from flint import arb, ctx


ctx.prec = 128
PI = arb.pi()
ONE = arb(1)


def beta_offset(eta):
    if eta == 0:
        return ONE
    if eta == 1:
        return arb(0)
    return 1 + eta * eta.log() / (1 - eta)


def reflected_denominators(kappa, eta, offset):
    saddle = kappa * (1 + eta) / 2
    real_center = 2 * (1 + saddle**2).sqrt() - 2 * saddle * saddle.asinh()
    difference = kappa * (1 - eta) * offset
    return real_center - difference, real_center + difference, saddle


def bound_sector_cells():
    cells = 200
    upper_kappa = arb(2).sqrt()
    endpoints = [arb(j) / cells for j in range(cells + 1)]
    d_values = [beta_offset(endpoint) for endpoint in endpoints]
    for i in range(cells):
        kappa = (1 + (upper_kappa - 1) * endpoints[i]).union(
            1 + (upper_kappa - 1) * endpoints[i + 1]
        )
        log_kappa = kappa.log()
        for j in range(cells):
            eta = endpoints[j].union(endpoints[j + 1])
            offset = d_values[j + 1].union(d_values[j]) - log_kappa
            main, secondary, _ = reflected_denominators(kappa, eta, offset)
            assert main > 0 and secondary > 0
            theta = (PI * kappa * eta / main).atan()
            psi = PI / 2 - (2 * offset / PI).atan()
            gamma_angle = theta / 2
            if j:
                gamma_angle = min(gamma_angle.upper(), -endpoints[j].log().lower() / 2)
            assert theta + gamma_angle < arb("1.526")
            assert psi - theta + gamma_angle < arb("1.526")


def bound_cells_above_h_one():
    cells = 160
    lower_kappa = arb(2).sqrt()
    lower_eta = arb(3) / 8
    eta_endpoints = [lower_eta + (1 - lower_eta) * j / cells for j in range(cells + 1)]
    offsets = [beta_offset(endpoint) for endpoint in eta_endpoints]
    center, _, _ = reflected_denominators(arb(2), lower_eta, offsets[0] - arb(2).log())
    assert center / (2 * lower_eta) < 1
    center, _, _ = reflected_denominators(lower_kappa, lower_eta, offsets[0] - lower_kappa.log())
    assert center / (lower_kappa * lower_eta) < 2
    for i in range(cells):
        kappa = (lower_kappa + (2 - lower_kappa) * i / cells).union(
            lower_kappa + (2 - lower_kappa) * (i + 1) / cells
        )
        for j in range(cells):
            eta = eta_endpoints[j].union(eta_endpoints[j + 1])
            offset = offsets[j].union(offsets[j + 1]) - kappa.log()
            main, secondary, saddle = reflected_denominators(kappa, eta, offset)
            if main < kappa * eta:
                continue
            assert secondary > 0 and saddle < lower_kappa


def bound_rotated_secondary_cells():
    cells = 300
    lower_kappa = arb(2).sqrt()
    lower_eta = arb(1) / 8
    eta_endpoints = [lower_eta + (1 - lower_eta) * j / cells for j in range(cells + 1)]
    offsets = [beta_offset(endpoint) for endpoint in eta_endpoints]
    center, _, _ = reflected_denominators(arb(4), lower_eta, offsets[0] - arb(4).log())
    assert center / (4 * lower_eta) < 1
    center, _, _ = reflected_denominators(lower_kappa, lower_eta, offsets[0] - lower_kappa.log())
    assert center / (lower_kappa * lower_eta) < arb("5.41")
    for i in range(cells):
        kappa = (lower_kappa + (4 - lower_kappa) * i / cells).union(
            lower_kappa + (4 - lower_kappa) * (i + 1) / cells
        )
        log_kappa = kappa.log()
        for j in range(cells):
            eta = eta_endpoints[j].union(eta_endpoints[j + 1])
            offset = offsets[j].union(offsets[j + 1]) - log_kappa
            main, _, saddle = reflected_denominators(kappa, eta, offset)
            if main < kappa * eta:
                continue
            assert main > 0
            theta = (PI * kappa * eta / main).atan()
            psi = PI / 2 - (2 * offset / PI).atan()
            assert abs(psi - theta) < arb("0.85")
            assert (main**2 + (PI * kappa * eta)**2).sqrt() < 3
            assert saddle < arb("2.1")


def beta_margins(shape, saddle, weight_power, phase, fourth, tail_prefactor):
    n, scale = arb(shape), arb(saddle)
    base = 1 + scale / (4 * n)
    lost = 2 * n * base**(-n + 1) / ((PI * scale).sqrt() * (n - 1))
    main = arb(phase).cos() * (1 - weight_power / (2 * (n - arb("1.5"))) - lost)
    shifted = n - weight_power
    ratio = (n / (shifted - 1)).sqrt()
    jacobian = ratio * (
        arb("0.125") * n / (2 * scale * (shifted - arb("1.5")))
        + 3 * arb(fourth) * n**2
        / (4 * scale**2 * (shifted - arb("1.5")) * (shifted - arb("2.5")))
    )
    tail = tail_prefactor * n * base**(-shifted + 1) / ((PI * scale).sqrt() * (shifted - 1))
    return main, jacobian, tail


if __name__ == "__main__":
    assert PI * arb(5).sqrt() / 9 < arb("0.781")
    assert arb("0.781").atan() < arb("0.664")
    assert (PI / arb(5).log()).atan() < arb("1.1")
    assert 1 / ((PI / arb("0.781")).exp() - 1) < arb("0.019")
    assert arb("1.1").cos() - arb("0.781") / arb("1.9") > arb("0.04")
    assert arb(63) / 64 * (1 - arb(2).log()) - arb(64).log() / 64 > arb("0.237")
    assert (PI / (2 * arb("0.237"))).atan() < arb("1.423")
    real = 2 * arb(2).sqrt() - 2 * ONE.asinh() - 2 * (arb(65) / 64).asinh() / 64
    assert real - 2 * (1 - arb(2).log()) > arb("0.42")
    assert PI / (32 * arb("0.42")) < arb("0.234")
    assert arb("0.234").atan() < arb("0.230")
    assert arb("1.308").cos() - arb("0.230").tan() > arb("0.02")

    main, jacobian, tail = beta_margins(65, 17, 7, "1.45", "6.2", 6 * arb(2).sqrt())
    assert main > arb("0.10") and jacobian < arb("0.029") and tail < arb("0.039")
    print(f"r/a >= 1: main {main}, Jacobian {jacobian}, tail {tail}")
    main, jacobian, tail = beta_margins(401, 78, 27, "1.53", "9", 24 * arb(3).sqrt())
    assert main > arb("0.038") and jacobian < arb("0.003") and tail < arb("0.00001")
    print(f"r/a >= 1/2: main {main}, Jacobian {jacobian}, tail {tail}")
    bound_sector_cells()
    print("All 40,000 sector cells passed")
    bound_cells_above_h_one()
    print("All 25,600 constrained cells for h >= 1 passed")
    main, jacobian, tail = beta_margins(401, 53, 5, "1.03", "9", 24 * arb(3).sqrt())
    assert main - arb("0.002") > arb("0.5")
    assert jacobian < arb("0.004") and tail < arb("0.0001")
    print(f"h >= 1, a <= 8/3: main {main}, Jacobian {jacobian}, tail {tail}")
    bound_rotated_secondary_cells()
    print("All 90,000 constrained cells for h >= 1 and a <= 8 passed")
    saddle_bound = arb("2.1")
    real_center = 2 * (1 + saddle_bound**2).sqrt() - 2 * saddle_bound * saddle_bound.asinh()
    assert real_center + saddle_bound > arb("0.5")
    assert saddle_bound.asinh() + arb("0.5") < 2
    assert (PI / 72).sin() > arb("0.04")
    assert 10 * arb("2.1")**5 * arb("1.1") * (arb(401) / 4).exp() * (arb(4) / 3)**(-396) < arb("0.001")
    main, jacobian, tail = beta_margins(401, 133, 5, "0.89", "12", 100 * (1 + saddle_bound**2).sqrt())
    assert main - arb("0.002") > arb("0.6")
    assert jacobian < arb("0.002") and tail < arb("1e-10")
    print(f"h >= 1, a <= 8: main {main}, Jacobian {jacobian}, tail {tail}")
