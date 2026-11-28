"""Directed-rounding verification of the two c extrema and d separation."""

import cmath, math
from flint import acb, arb, ctx

ctx.prec = 88
PI = arb.pi()
IPI = acb(0, PI)


def box(a, b):
    return arb((a + b) / 2, (b - a) / 2)


def data(u, r, need=0):
    B = (1 + u + ((1 + u) ** 2 + 4 * u * r).sqrt()) / 2
    t = 1 + r / B
    w = (B - 1) / (B + 1)
    if abs(w).upper() < arb(".47"):
        ww = w * w
        # Centered logarithm expansion, with absolute geometric tail.
        K = 8
        b = acb(0)
        for j in range(K - 1, -1, -1):
            b = 1 / arb(2 * j + 3) + ww * b
        rad = (abs(ww) ** K / (2 * K + 3) / (1 - abs(ww))).upper()
        b += acb(arb(0, rad), arb(0, rad))
        f = (1 - w) * (1 + ww * b)
        h = 2 * t - (1 + u) * t * f
        g = (1 - w) / 2 * (1 - (1 - w) * w * b)
        hp = -t * t * g
    else:
        b = B.log()
        h = 2 * t - (1 + 1 / u) * b
        hp = (b - B + 1) / (u * u)
    if not need:
        return h, hp
    # hpp from g' integral, quadrature enclosures when cancellation is large
    if abs(u).lower() > 0.4:
        hpp = (-t * t / (2 * B - 1 - u) - 2 * hp) / u
    else:
        s2 = acb(0)
        for j in range(8):
            x = arb(2 * j + 1, 1) / 16
            s2 += (x / (1 + x * (B - 1))) ** 2 / 8
        tp = -t * (t - 1) / (2 * B - 1 - u)
        hpp = 2 * tp * hp / t + t * t * s2 * (t + u * tp)
    return h, hp, hpp


def numeric(q, T):
    r = math.exp(1 - 1 / T) if T else 0
    p = 1 - q
    s = 1 + p
    z = -0.1 - 0.3j
    for _ in range(9):
        u = p * (1 + q * z)
        B = (1 + u + cmath.sqrt((1 + u) ** 2 + 4 * u * r)) / 2
        t = 1 + r / B
        l = cmath.log(B)
        h = -1 + T * (1 + 2 * t - (1 + 1 / u) * l - 1j * math.pi)
        hp = (l - B + 1) / u**2
        hpp = (-t * t / (2 * B - 1 - u) - 2 * hp) / u
        D = s * T * hp / h
        D1 = s * T * hpp / h - D**2 / s
        a = 1 + q * z
        b = 1 - p * z
        val = z - a * b * D
        dv = 1 - (q * b - p * a) * D - a * b * D1 * p * q
        z -= val / dv
    return z, 1 / dv


def expT(T):
    if T > 0:
        return (1 - 1 / T).exp()
    if T.upper() <= 0:
        return arb(0)
    return arb(0).union((1 - 1 / T.upper()).exp().upper())


def root(q, T, r):
    p = 1 - q
    s = 1 + p
    qm = float(q.mid())
    tm = float(T.mid())
    z, d = numeric(qm, tm)
    z = acb(z)
    d = acb(d)

    def Fprime(z):
        a = 1 + q * z
        b = 1 - p * z
        u = p * a
        h, hp, hpp = data(u, r, 1)
        m = -1 + T * (1 + h - IPI)
        l = s * T * hp / m
        l1 = s * T * hpp / m - l * l / s
        return 1 - (q * b - p * a) * l - p * q * a * b * l1

    # Mean-value control over the parameter rectangle at the numerical center.
    A = 1 + q * z
    b = 1 - p * z
    u = p * A
    h, hp, hpp = data(u, r, 1)
    m = -1 + T * (1 + h - IPI)
    D = s * T * hp / m
    D1 = s * T * hpp / m - D**2 / s
    B = (1 + u + ((1 + u) ** 2 + 4 * u * r).sqrt()) / 2
    t = 1 + r / B
    Hr = 1 / B
    hpr = -t / ((2 * B - 1 - u) * B)
    Fq = -z * (A + b) * D - A * b * (-D / s + D1 * (-A + p * z))
    rT = r / T**2 if T > arb(1) / 16 else arb(1, 1)
    Ft = -A * b * s * (-hp / m**2 + T * rT * (hpr / m - hp * T * Hr / m**2))
    q0 = q.mid()
    T0 = T.mid()
    r0 = expT(T0)
    p0 = 1 - q0
    a0 = 1 + q0 * z
    b0 = 1 - p0 * z
    h0, hp0 = data(p0 * a0, r0)
    val0 = z - a0 * b0 * (1 + p0) * T0 * hp0 / (-1 + T0 * (1 + h0 - IPI))
    err = abs(d).upper() * (
        abs(val0).upper() + abs(Fq).upper() * q.rad() + abs(Ft).upper() * T.rad()
    )
    rad = err * 2 + arb("1e-13")
    if not rad < arb(3) / 10:
        return
    delz = acb(arb(0, rad), arb(0, rad))
    kraw = abs(1 - d * Fprime(z + delz)).upper()
    if not kraw < arb(8) / 25:
        return
    return z + delz


def vertical(q, T):
    r = expT(T)
    p = 1 - q
    s = 1 + p
    z = root(q, T, r)
    if z is None:
        return False
    P = p * (1 + q * z.real)
    V = p * q * z.imag
    if not (P > 0 and P < 1 and abs(V) < (1 - P * P).sqrt()):
        return False
    hr = data(acb(P, V), r)[0]
    center = (
        p * abs(acb(P, V)).log()
        + q * abs(1 - acb(P, V)).log()
        + s * abs(-1 + T * (1 + hr - IPI)).log()
    )
    assert abs(1 - P).lower() > 0
    # enumerate normalized v range [-1,1] where v=t*sqrt(1-P^2).
    top = (1 - P * P).sqrt()

    def validate(a, b, level):
        w = box(a, b)
        v = w * top
        u = acb(P, v)
        hu, hp = data(u, r)
        m = -1 + T * (1 + hu - IPI)
        c_branches = abs(hu.imag) < PI
        # own derivative sign, or strict convexity on central interval containing saddle
        good = False
        if v > V or v < V:
            # sign may establish monotonicity, but not enough for central overlap.
            d0 = (
                v * (p / (P * P + v * v) + q / ((1 - P) ** 2 + v * v))
                - (s * T * hp / m).imag
            )
            good = (v > V and d0 > 0) or (v < V and d0 < 0)
        if not good:
            _, _, hpp = data(u, r, 1)
            D = s * (T * hpp / m - (T * hp / m) ** 2)
            cur = (
                p * (P * P - v * v) / (P * P + v * v) ** 2
                + q * ((1 - P) ** 2 - v * v) / ((1 - P) ** 2 + v * v) ** 2
                - D.real
            )
            # A cover by strictly increasing derivative cells or cells where the
            # derivative already points away from the stationary level suffices.
            good = cur > 0
        if good:
            hh = data(1 / u, r)[0]
            good = abs(hh.imag) < PI
            if good:
                dist = (
                    (-1 + T * (1 + hh.real)) ** 2 + T**2 * (PI - abs(hh.imag)) ** 2
                ).sqrt()
                dlog = q * abs(1 - u).log() - abs(u).log() + s * dist.log()
                good = dlog > center
        if good and c_branches:
            return True
        if level >= 10:
            return False
        mid = (a + b) / 2
        return validate(a, mid, level + 1) and validate(mid, b, level + 1)

    return validate(-1, 0, 0) and validate(0, 1, 0)


def circle(q, T):
    r = expT(T)
    p = 1 - q
    z = root(q, T, r)
    if z is None:
        return False
    us = p * (1 + q * z)
    Y = (-1 + p * z) / us.sqrt()
    if not Y.real < -abs(Y.imag):
        return False

    def allowed(a, b, typ, lev):
        e = acb(0, PI * box(a, b)).exp()
        V = Y * e
        y = q * V
        A = (1 + y * y / 4).sqrt()
        u = (A + y / 2) ** 2
        ok = u.real > 0
        if ok:
            hu, hp, hpp = data(u, r, 1)
            m = -1 + T * (1 + hu - IPI)
            C = T * hp / m
            C1 = T * hpp / m - C**2
            gy = (arb(1) / 2 + u * C) / A
            gyy = (C + u * C1) * u / A**2 - gy * y / (4 * A * A)
            slope = -(V * gy).imag
            curvature = -(V * gy + q * V * V * gyy).real
            ok = abs(hu.imag) < PI and (
                curvature > 0
                if typ == 0
                else slope > 0
                if typ == 1
                else curvature < 0
                if typ == 2
                else slope < 0
            )
        if ok:
            return True
        if lev >= 9:
            return False
        mid = (a + b) / 2
        return allowed(a, mid, typ, lev + 1) and allowed(mid, b, typ, lev + 1)

    return all(
        allowed(a, b, j, 0)
        for j, (a, b) in enumerate(
            [(-0.25, 0.25), (0.25, 0.75), (0.75, 1.25), (1.25, 1.75)]
        )
    )


def certify(name, predicate, lo, hi):
    accepted = 0
    tested = 0

    def rec(a, b, c, d, depth=0):
        nonlocal accepted, tested
        tested += 1
        if predicate(box(a, b), box(c, d)):
            accepted += 1
            return
        if depth >= 24:
            raise ArithmeticError((a, b, c, d))
        if (b - a) * 1.7 > d - c:
            m = (a + b) / 2
            rec(a, m, c, d, depth + 1)
            rec(m, b, c, d, depth + 1)
        else:
            m = (c + d) / 2
            rec(a, b, c, m, depth + 1)
            rec(a, b, m, d, depth + 1)

    # All subdivisions and all endpoints in box() are dyadic, representable
    # exactly in binary64 up through the finite allowed recursion depths.
    rec(lo, hi, 0, 1)
    print(name, "accepted", accepted, "of", tested, "closed parameter cells.")


if __name__ == "__main__":
    certify("small-q circle", circle, 0, 0.125)
    certify("bulk vertical contour", vertical, 0.125, 0.875)
