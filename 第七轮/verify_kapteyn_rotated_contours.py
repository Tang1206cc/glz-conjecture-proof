"""First temporal disks, 90°<=arg a<=120°, 1/64<=|a|<=32, 1/64<=r<=1.
Uses outward-rounded Arb intervals. Two arguments specify a block range in 0..32.
"""

import sys
from flint import arb, acb, ctx

ctx.prec = 80
I = acb(0, 1)
pi = arb.pi()
l2 = arb(2).log()


def iv(j, n):
    return arb(2 * j + 1, 1) / (2 * n)


def evaluate(w, L):
    a = w.exp()
    B = 1 + a
    r = L.exp()
    g2 = 4 * a * r / B**2
    b = (1 + g2).sqrt()
    d = g2 / (b + 1)
    D = d - ((b + 1) / 2).log() - (1 + 1 / a).log()
    h = L + 2 + B * D
    W = 2 * b + arb(4).log() + L + w - 2 * B.log() - 2 * (b + 1).log()
    return a, B, b, h, W, 1 + B * d / 2, 1 + a * D + d * (1 - a) / 2, b, b * (1 - a) / B


def cell(A, Q, L):
    x = l2 * (11 * iv(*A) - 6)
    t = pi * (arb("0.5") + iv(*Q) / 6)
    l = 6 * l2 * (iv(*L) - 1)
    w = acb(x, t)
    rot = (-I * t / 3).exp()
    a, B, b, h0, W0, hl, hw, Wl, Ww = evaluate(w, l)
    m = acb(x.mid(), t.mid())
    e = evaluate(m, l.mid())
    h = e[3] + hl * (l - l.mid()) + hw * (w - m)
    W = e[4] + Wl * (l - l.mid()) + Ww * (w - m)
    if not (
        abs(h.imag) < pi and abs(W.imag) < 4 and (h.real < 0 or abs(h) < arb("2.3"))
    ):
        return False
    br = B * rot
    if not (br.real > 0 and (W.real < 0 or abs((br * W).imag) < pi * br.real)):
        return False
    if not (h.real < 0 or abs((h * rot).imag) < pi * rot.real):
        return False
    AA = [h - I * pi, h + I * pi]
    R = min(abs(z).upper() for z in AA)
    if h.real.upper() >= 0 and not (R < 4):
        return False
    obs = [2 * pi * I * s * v for s in (1, -1) for v in (acb(1), a, B)]
    obs.extend(B * (W + I * pi * k) for k in (-5, -3, -1, 1, 3, 5))
    for A in AA:
        C = A * rot
        if C.real < 0 or abs(C.imag).lower() > R:
            continue
        for P in obs:
            Z = P * rot
            if Z.real < 0 or Z.imag * C.imag > 0 or abs(P).lower() > 2 * C.real.upper():
                continue
            s2 = abs(P) ** 2
            dot = (C * Z.conjugate()).real
            if s2.lower() > 2 * dot.upper():
                continue
            H = dot / s2
            if H.upper() < 1:
                T = arb(1)
            elif H.lower() > 1:
                T = H
            else:
                T = arb(1).union(H.upper())
            if not abs(T * Z - C).lower() > R:
                return False
    return True


counts = [0] * 40


def check(args, depth):
    if cell(*args):
        counts[depth] += 1
        return
    assert depth < 34, args
    widths = [v / den for v, (_, den) in zip((7.63, 0.524, 4.16), args)]
    axis = max(range(3), key=widths.__getitem__)
    j, n = args[axis]
    for step in (0, 1):
        sub = list(args)
        sub[axis] = (2 * j + step, 2 * n)
        check(sub, depth + 1)


if __name__ == "__main__":
    lo = int(sys.argv[1])
    hi = int(sys.argv[2])
    for j in range(lo, hi):
        for k in range(4):
            for l in range(18):
                check([(j, 32), (k, 4), (l, 18)], 0)
        print("completed", j + 1, "/32", sum(counts), flush=True)
