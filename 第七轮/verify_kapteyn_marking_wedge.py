"""Certify the two-segment marking contour for 0 <= p <= 1/8 and 0 <= T <= 1."""

import sys, math
from flint import acb, arb
import verify_kapteyn_marking_bulk as base

PI = arb.pi()
IP = acb(0, PI)
AL = 1 / arb(3).sqrt()
E = acb(-AL, 1)
J = arb(7) / 10

ordinary_numeric = base.numeric


def endpoint_seed(q, T):
    if 1 - q > 1e-4:
        return ordinary_numeric(q, T)
    r = math.exp(1 - 1 / T) if T else 0
    C = -T * (1 + r) ** 2 / (2 * (-1 + T * (2 + r - 1j * math.pi)))
    return C / (1 - C), 1 / (1 - C)


base.numeric = endpoint_seed


def verify(p, T):
    r = base.expT(T)
    q = 1 - p
    s = 1 + p
    z = base.root(q, T, r)
    if z is None:
        return False
    A = 1 + q * z.real
    K = q * z.imag
    U = p * acb(A, K)
    h = base.data(U, r)[0]
    if not (
        A > 0
        and p * A < arb(1) / 2
        and p * J < arb(1) / 8
        and abs(K) < J
        and abs(U) < 1
    ):
        return False
    usc = abs(U)
    central = (p * usc.log()).upper() if usc > 0 else arb(0)
    central += q * abs(1 - U).log() + s * abs(-1 + T * (1 + h - IP)).log()

    def dcheck(u):
        mag = abs(u)
        if mag > 1:
            return True
        if mag < arb(1) / 64:
            # For |u|<=1/64, |arg u|<=2*pi/3, r<=1, the d-wave regular
            # log has Re < -1. Thus every normalized time denominator is >=1.
            return (q * (1 - mag).log() - (arb(1) / 64).log()) > central
        if not mag > 0:
            return False
        B = (1 + u + ((1 + u) ** 2 + 4 * u * r).sqrt()) / 2
        H = 2 * (1 + r * u / B) - (1 + u) * (B.log() - u.log())
        if not abs(H.imag) < PI:
            return False
        d = ((-1 + T * (1 + H.real)) ** 2 + T**2 * (PI - abs(H.imag)) ** 2).sqrt()
        return q * abs(1 - u).log() - mag.log() + s * d.log() > central

    def inner(lo, hi, lev):
        w = base.box(lo, hi) * J
        X = acb(A, w)
        u = p * X
        h, hp, hpp = base.data(u, r, 1)
        m = -1 + T * (1 + h - IP)
        D = s * T * hp / m
        t = w / (A * A + w * w) + p * q * w / ((1 - p * A) ** 2 + (p * w) ** 2) - D.imag
        good = (w > K and t > 0) or (w < K and t < 0)
        if not good:
            lap = (
                (A * A - w * w) / (A * A + w * w) ** 2
                + p
                * q
                * ((1 - p * A) ** 2 - (p * w) ** 2)
                / ((1 - p * A) ** 2 + (p * w) ** 2) ** 2
                - p * (s * T * hpp / m - D**2 / s).real
            )
            good = lap > 0
        if good and abs(h.imag) < PI and dcheck(u):
            return True
        if lev >= 8:
            return False
        mid = (lo + hi) / 2
        return inner(lo, mid, lev + 1) and inner(mid, hi, lev + 1)

    def outer(u, pu):
        if abs(u) > 1:
            return True
        h, hp = base.data(u, r)
        baseSlope = (pu - q / (1 - u)) * E
        if not abs(h.imag) < PI:
            return False
        for sign in (-1, 1):
            m = -1 + T * (1 + h + sign * IP)
            rate = (baseSlope + s * T * hp * E / m).real
            if not rate > 0:
                return False
        return dcheck(u)

    def before(lo, hi, lev):
        c = J + (1 - J) * base.box(lo, hi)
        Z = A + (c - J) * (-AL) + acb(0, c)
        u = p * Z
        if outer(u, 1 / Z):
            return True
        if lev >= 8:
            return False
        m = (lo + hi) / 2
        return before(lo, m, lev + 1) and before(m, hi, lev + 1)

    def after(lo, hi, lev):
        v = base.box(lo, hi)
        if v < p:
            return True

        def btest(a, b, depth):
            rr = base.box(a, b)
            if rr * v < p or rr * v > p:
                return True
            if v > 0:
                exact = p / v
                if not rr.overlaps(exact):
                    return True
                rr = rr.intersection(exact)
            Z = rr * (A + AL * J) + E
            u = v * Z
            if outer(u, rr / Z):
                return True
            if depth == 5:
                return False
            m = (a + b) / 2
            return btest(a, m, depth + 1) and btest(m, b, depth + 1)

        good = btest(0, 1, 0)
        if good:
            return True
        if lev >= 11:
            return False
        m = (lo + hi) / 2
        return after(lo, m, lev + 1) and after(m, hi, lev + 1)

    return inner(-1, 1, 0) and before(0, 1, 0) and after(0, 1, 0)


if __name__ == "__main__":
    lo, hi, tl, th = (
        map(float, sys.argv[1:5]) if len(sys.argv) > 1 else (0, 0.125, 0, 1)
    )
    ct = [0, 0]

    def rec(a, b, c, d, l):
        ct[1] += 1
        if verify(base.box(a, b), base.box(c, d)):
            ct[0] += 1
            return
        if l >= 24:
            raise ArithmeticError((a, b, c, d))
        if (b - a) * 6 > d - c:
            m = (a + b) / 2
            rec(a, m, c, d, l + 1)
            rec(m, b, c, d, l + 1)
        else:
            m = (c + d) / 2
            rec(a, b, c, m, l + 1)
            rec(a, b, m, d, l + 1)

    rec(lo, hi, tl, th, 0)
    print("Certified wedge:", ct)
