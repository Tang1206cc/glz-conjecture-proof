"""Certify the variation bound for the common Beta transform by Arb intervals."""

from math import log1p
from flint import arb, ctx


def hull(lower, upper):
    return arb(lower).union(arb(upper))


def mode(g):
    return g / (1 + (1 + g * g).sqrt())


def inverse_enclosure(g_float, t_float):
    """Bracket both real inverse branches at a vertex, using rigorous signs."""
    g, t = arb(g_float), arb(t_float)
    z0 = mode(g)
    z_approx = float(z0)

    def height(z):
        return g * (z0 - z) + (-z0**2).log1p() - (-z**2).log1p()

    intervals = []
    for side in (-1, 1):
        inner, outer = z_approx, float(side)
        for _ in range(42):
            middle = (inner + outer) / 2
            value = (
                g_float * (z_approx - middle) + log1p(-z_approx * z_approx)
                - log1p(-middle * middle)
            )
            if value > t_float:
                outer = middle
            else:
                inner = middle
        center = (inner + outer) / 2
        lower, upper = center - 2e-10, center + 2e-10
        if side < 0:
            assert upper < z0 and height(arb(upper)) < t < height(arb(lower))
        else:
            assert lower > z0 and height(arb(lower)) < t < height(arb(upper))
        intervals.append((lower, upper))
    return intervals


def verify_variation():
    # Floats only choose rational grid endpoints and candidate inverse brackets.
    # Each accepted endpoint and each box evaluation uses Arb enclosures.
    parameter_steps = 160
    gs = [0.71 * i / parameter_steps for i in range(parameter_steps + 1)]
    ts = [1 / 256]
    while ts[-1] < 2:
        ts.append(min(2, ts[-1] * 1.01))
    assert arb(gs[-1]) > arb(1, 0) / arb(2).sqrt()
    assert all(a < b for a, b in zip(gs, gs[1:]))
    assert all(a < b for a, b in zip(ts, ts[1:]))

    previous = [inverse_enclosure(gs[0], t) for t in ts]
    largest = arb(0)
    for j in range(parameter_steps):
        current = [inverse_enclosure(gs[j + 1], t) for t in ts]
        g = hull(gs[j], gs[j + 1])
        z0 = mode(g)
        amplitude = (2 / (2 / (1 - z0**2) + g * z0)).sqrt()

        def density(z, derivative=False):
            gap = 1 - z**2
            slope = abs(2 * z - g * gap)
            assert slope > 0
            if derivative:
                return (2 + g * z * gap) * gap.sqrt() / slope**3
            return gap.sqrt() / slope

        variation = arb(0)
        for i in range(len(ts) - 1):
            t = hull(ts[i], ts[i + 1])
            # z_-(g,t) increases in g and decreases in t.
            # z_+(g,t) increases in both.
            left = hull(previous[i + 1][0][0], current[i][0][1])
            right = hull(previous[i][1][0], current[i + 1][1][1])
            difference = (
                1 / (2 * t * t.sqrt())
                - (density(left, True) + density(right, True)) / amplitude
            )
            variation += abs(difference).upper() * (arb(ts[i + 1]) - arb(ts[i]))
        left = hull(previous[-1][0][0], current[-1][0][1])
        right = hull(previous[-1][1][0], current[-1][1][1])
        variation += (density(left) + density(right)) / amplitude + 1 / arb(2).sqrt()
        assert variation < arb("2.60")
        largest = max(largest, variation.upper())
        previous = current
    print(f"Variation above 1/256, including the tail: at most {largest}")


def verify_local_bound():
    g = arb("0.71")
    radius = arb("0.35")
    correction = (2 * g / 3) * arb("0.75") * (g / 2).exp()
    assert correction < arb("0.507")
    assert arb("0.5") * (1 - correction).sqrt() > radius
    defect = (
        correction / (2 * (1 + (1 - correction).sqrt()))
        + g * (g / 4).exp() / 16
    )
    assert defect < arb("0.205")
    ratio = 1 / (256 * radius**2)
    derivative = (
        g**2 / 2
        + arb("0.205") / radius**3
        * (2 * (1 + ratio) / (1 - ratio)**3 + 1 / (1 - ratio)**2 - 3)
    )
    assert derivative < 2
    assert derivative + (1 + derivative / 256) / 2 < arb("2.6")
    assert arb("2.60") + 3 * arb("2.6") / 16 < 4
    half_mode = arb("1.5").sqrt()
    assert 2 * half_mode + ((half_mode - 1) / (half_mode + 1)).log() > 0
    print("Local inverse bound and total normalized variation below 4 verified")


def verify_right_margins():
    pi = arb.pi()
    m = arb("400.5")
    h_two_one = arb(17).sqrt() - 1 - 3 * ((3 + arb(17).sqrt()) / 4).log()
    assert h_two_one < arb("1.4")
    assert 1 / (12 * arb(1).cos()**3) < 1 / arb("1.8")
    for h, beta_error, mu_error, mu_angle, tangent, minimum_t in (
        ("1", "0.31", "0.32", "0.33", "0.925", 60),
        ("1.4", "0.20", "0.21", "0.213", "1.16", 58),
    ):
        h, beta_error, mu_error, mu_angle, tangent = map(
            arb, (h, beta_error, mu_error, mu_angle, tangent)
        )
        rho = (h**2 + pi**2).sqrt()
        assert pi / rho > arb("0.91")
        assert m / (2 * rho) > minimum_t
        assert (pi**2 - h * arb("1.47")) / rho > arb("2.27")
        assert pi * (h + arb("1.47")) / (pi**2 - h * arb("1.47")) < tangent
        assert 1 / (arb("1.8") * minimum_t) < arb("0.01")
        gamma_error = (1 / (arb("7.2") * minimum_t)).exp() - 1
        assert beta_error + (1 + beta_error) * gamma_error < mu_error
        assert mu_error.asin() < mu_angle
        projected_angle = mu_angle + arb("0.01") + (
            (tangent + arb("0.001")) / arb("0.999")
        ).atan()
        assert projected_angle < arb("1.09")
    assert arb("0.68") * arb("-0.01").exp() * arb("0.6") * arb("1.09").cos() > arb("0.15")
    ratio = arb("0.5").exp() / 2
    assert 1 / m + ratio.log() < 0
    assert 5 * 10**9 * m * ratio**m < arb("0.01")
    print("Elementary Gamma and phase margins of both right windows verified")


if __name__ == "__main__":
    with ctx.workprec(100):
        verify_local_bound()
        verify_variation()
        verify_right_margins()
