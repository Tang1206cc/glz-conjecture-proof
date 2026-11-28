"""Local marking Hessian, uniformly for half density and 0 <= r <= 40."""

from flint import acb, arb, ctx

ctx.prec = 100
i = acb(0, 1)
top = 1 / (5 - arb(40).log())


def box(left, right):
    return arb((left + right) / 2, (right - left) / 2)


def r_value(t):
    return (5 - 1 / t).exp() if t != 0 else arb(0)


def quantities(z, t, r):
    dis = ((1 + z)**2 + 4 * r * z).sqrt()
    B = (1 + z + dis) / 2
    Bz = (1 + (1 + z + 2*r) / dis) / 2
    lb = B.log()
    H = -1 + t * (7 + 2*r/B - (1 + 1/z) * lb - i*arb.pi())
    hz = t * (lb - B + 1) / z**2
    hzz = (t * Bz * (1/B - 1) - 2*z*hz) / z**2
    F = (1/z - 1/(1-z) + 3*hz/H) / 2
    Fz = (-1/z**2 - 1/(1-z)**2 + 3*(hzz/H - (hz/H)**2)) / 2
    return F, Fz, H


def verify(left, right, depth=0):
    t = box(left, right)
    r = box(r_value(left), r_value(right))
    tm, rm = t.mid(), r.mid()
    if rm < 1:
        point = acb(.5, -.08)
    elif rm < 10:
        point = acb(.4, -.15)
    else:
        point = acb(.21, -.08)
    for _ in range(12):
        F, Fz, _ = quantities(point, tm, rm)
        candidate = complex(point - F/Fz)
        point = acb(candidate.real, candidate.imag)
    _, slope, _ = quantities(point, tm, rm)
    residual = abs(quantities(point, t, r)[0] / slope).upper()
    rad = 2 * residual + arb("1e-17")
    z = point + acb(arb(0, rad), arb(0, rad))
    _, Fz, H = quantities(z, t, r)
    if (residual + rad * abs(1 - Fz / slope) < rad and 0 < z.real
            and abs(z) < 1
            and (-Fz * (2*z*(1-z)/(1+z))**2).real > arb(1)/15):
        if z.imag < 0:
            return 1
        # At real z, Im F < 0 for t>0 as log(B)-B+1<0.
        strip = acb(z.real, arb(0).union(z.imag))
        if quantities(strip, t, r)[1].real < 0:
            return 1
    if depth >= 23:
        raise ArithmeticError((float(left), float(right), z, H))
    mid = (left+right)/2
    return verify(left, mid, depth+1) + verify(mid, right, depth+1)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", type=int)
    parser.add_argument("--parts", type=int, default=64)
    args = parser.parse_args()
    if args.parts <= 0 or args.stage is not None and not 0<=args.stage<args.parts:
        parser.error("invalid partition")
    for j in range(args.parts) if args.stage is None else [args.stage]:
        print(j, verify(top*j/args.parts, top*(j+1)/args.parts), flush=True)
