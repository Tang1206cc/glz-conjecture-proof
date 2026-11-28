"""Certify the continuation and quantitative bounds in the 8 <= a <= 64 window."""

from flint import arb, ctx


def verify_parameter_cover():
    pi = arb.pi()
    kappa_min, kappa_max = arb(2).sqrt(), arb(7)
    eta_min, eta_max = arb(1) / 64, arb(1) / 8
    rows, columns = 192, 96
    queue = [
        (arb(i) / rows, arb(i + 1) / rows, arb(j) / columns, arb(j + 1) / columns, 0)
        for i in range(rows) for j in range(columns)
    ]
    excluded, accepted = 0, 0
    while queue:
        i0, i1, j0, j1, depth = queue.pop()
        kappa = (kappa_min + (kappa_max - kappa_min) * i0).union(
            kappa_min + (kappa_max - kappa_min) * i1
        )
        eta_lo, eta_hi = (eta_min + (eta_max - eta_min) * point for point in (j0, j1))
        eta = eta_lo.union(eta_hi)
        # 1 + eta log(eta)/(1-eta) decreases.
        offset_lo = 1 + eta_hi * eta_hi.log() / (1 - eta_hi)
        offset_hi = 1 + eta_lo * eta_lo.log() / (1 - eta_lo)
        offset = offset_lo.union(offset_hi) - kappa.log()
        saddle = kappa * (1 + eta) / 2
        center = 2 * (1 + saddle**2).sqrt() - 2 * saddle * saddle.asinh()
        real_part = center - kappa * (1 - eta) * offset
        product = kappa * eta
        if real_part < 3 * product:
            excluded += 1
            continue
        # Enclose the portion of the cell satisfying h >= 3.
        real_part = max(real_part.lower(), (3 * product).lower()).union(real_part.upper())
        theta = (pi * product / real_part).atan()
        psi = pi / 2 - (2 * offset / pi).atan()
        if (abs(psi - theta) < arb("1.40") and saddle < arb("3.30")
                and center + 3 * saddle > arb("2.8")
                and (real_part**2 + (pi * product)**2).sqrt() < arb("1.28")):
            accepted += 1
            continue
        if depth >= 9:
            raise ArithmeticError("A Gamma sector cell could not be enclosed")
        im, jm = (i0 + i1) / 2, (j0 + j1) / 2
        queue.extend(
            (left, right, low, high, depth + 1)
            for left, right in ((i0, im), (im, i1))
            for low, high in ((j0, jm), (jm, j1))
        )
    print(f"Gamma sector cover accepted {accepted} cells and excluded {excluded} cells")


def height(a, r):
    b = 1 + a
    shift = (1 + 4 * a * r / b**2).sqrt() - 1
    return r.log() + 2 - b * (1 + 1 / a).log() + b * (shift - (1 + shift / 2).log())


def verify_constants():
    pi, n = arb.pi(), arb(401)
    assert height(arb(8), arb(2)) > 3
    assert height(arb(64), arb(64) / 49) < 3
    assert height(arb(64), arb(32)) < 32
    assert (2 * arb("2.42").sinh() + arb("6.6")
            + (2 * pi / 3) * arb("2.42").cosh()) < 36
    assert arb("1.28") / 8 < arb("0.25")
    assert arb("0.56").sqrt() > arb("0.74")
    assert n / arb("1.28") > 313
    assert arb("0.04")**2 * arb("1.44") < (arb(2).sqrt() / 64
            * (9 + pi**2).sqrt()) / (8 * (1 + arb("3.3")**2).sqrt())
    assert 2 * pi / (4 * arb("0.04")**2) < 1000
    local = arb("0.74")
    y = arb("0.5") / local
    assert arb("0.252") / local**5 * (5 - 3*y**2) / (1-y**2)**2 < 16
    assert 1 + 1 / arb("1.40").cos() < 7

    assert 2 * (32**2 + pi**2).sqrt() / (n * pi) < arb("0.052")
    assert (32 + pi**2 / 32) / (3 * n) < arb("0.027")
    assert arb("1.40") + arb("0.052").asin() + arb("0.027") < arb("1.49")
    renormalize = arb(1)
    for j in range(1, 8):
        renormalize *= n / (n - j)
    assert renormalize < arb("1.1")
    assert (arb(2) / 3)**7 * (1 - 9/n) > arb("0.05")
    assert 20 * (arb(9)/8)**7 * arb("1.1") * (n/4).exp() * (arb(4)/3)**(-n+7) < arb("0.001")

    cutoff, lam = arb(1)/8, arb(313)
    lost = (n/pi).sqrt() / cutoff.sqrt() * (1+cutoff)**(-n+1) / (n-1)
    main = arb("1.49").cos() * (1 - 7/(2*(n-arb("1.5"))) - lost) - arb("0.002")
    reduced = n-7
    jacobian = (n/(reduced-1)).sqrt() * (
        arb("0.125")*n/(2*lam*(reduced-arb("1.5")))
        + 12*n**2/(lam**2*(reduced-arb("1.5"))*(reduced-arb("2.5")))
    )
    tail = (
        1000 * (1 + arb("3.30")**2).sqrt() * n
        * (1+cutoff)**(-reduced+1) / ((pi*lam).sqrt()*(reduced-1))
    )
    assert main > arb("0.07") and jacobian < arb("0.001") and tail < arb("1e-10")
    print(f"Gamma projection {main}, Jacobian {jacobian}, tail {tail}")

    u, z, t = arb("0.27"), arb(414), arb("0.12")
    assert (arb("2.34") - pi/3).cos() > u
    assert 9 * arb("400.5") / (2*arb("4.35")) > z
    error = (arb("0.25") / (u**arb("1.5")*z)
             + 585 * arb("0.75") / (u**arb("2.5")*z**2)
             + 161 * (-u*z*t).exp() / (pi.sqrt()*u*(z*t).sqrt()))
    assert error < arb("0.08")
    assert 160/u.sqrt() < 310 and 160/(pi.sqrt()*u) < 335
    print(f"Beta error < {error}")


if __name__ == "__main__":
    with ctx.workprec(120):
        verify_parameter_cover()
        verify_constants()
