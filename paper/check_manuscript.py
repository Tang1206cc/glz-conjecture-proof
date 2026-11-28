"""Independent, bounded audit of the GLZ definitions and archived row summaries."""
import json
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

from flint import fmpq_poly, fmpz_poly

ROOT = Path(__file__).resolve().parent.parent
X = fmpz_poly([0, 1])


def require(condition, message):
    if not condition:
        raise ValueError(message)


def defining_numerators(limit):
    # Include nodes one at a time. At node n, h_k(new) = h_k(old) + w_n h_{k-1}(new).
    h = [fmpz_poly([1])] + [fmpz_poly() for _ in range(limit)]
    samples = [h.copy()]
    for n in range(1, 2 * limit + 1):
        weight = n * (n + X)
        for k in range(1, limit + 1):
            h[k] = h[k] + weight * h[k - 1]
        samples.append(h.copy())
    result = {}
    for k in range(1, limit + 1):
        for i in range(k + 1):
            degree = 2 * k - i - 1
            power = 3 * k - i + 1
            # Extract [x^(j+1)] of (1-x)^power times the node series.
            coefficients = [
                sum((-1)**l * comb(power, l) * samples[j + 1 - l][k][i]
                    for l in range(j + 2))
                for j in range(degree + 1)
            ]
            result[k, i] = fmpz_poly(coefficients)
    return result


def variations(signs):
    nonzero = [s > 0 for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))


def negative_sturm_count(poly):
    # Endpoints used here are -infinity and zero, with poly(0) != 0.
    p = fmpq_poly(poly)
    if p.degree() == 0:
        return 0
    chain = [p, p.derivative()]
    while True:
        remainder = -(chain[-2] % chain[-1])
        if not remainder:
            break
        chain.append(remainder / abs(remainder.leading_coefficient()))
    require(chain[-1].degree() == 0, "Repeated root in independent Sturm check")
    infinity = variations(p.leading_coefficient() * (-1)**p.degree() for p in chain)
    return infinity - variations(p[0] for p in chain)


def check_definition(limit):
    roots = 0
    polynomials = defining_numerators(limit)
    for (k, i), poly in polynomials.items():
        degree = 2 * k - i - 1
        require(poly.degree() == degree and poly[0] == comb(k, i), (k, i, "normalization"))
        require(negative_sturm_count(poly) == degree, (k, i, "Sturm count"))
        roots += degree
    print(f"Definition and rational Sturm chain: {len(polynomials)} columns, {roots} negative roots.")
    return polynomials


def distinct_words(remaining, prefix, length):
    if len(prefix) == length:
        yield tuple(prefix)
        return
    for letter in remaining:
        if remaining[letter]:
            remaining[letter] -= 1
            prefix.append(letter)
            yield from distinct_words(remaining, prefix, length)
            prefix.pop()
            remaining[letter] += 1


def check_descent_words(polynomials, limit=3):
    # Rank 2*j-1 is barred j, rank 2*j is ordinary j.
    total = 0
    for k in range(1, limit+1):
        ordinary = tuple(2*j for j in range(1, k+1))
        barred = tuple(letter-1 for letter in ordinary)
        for i in range(k+1):
            histogram = Counter()
            for kept in combinations(barred, k-i):
                letters = ordinary + ordinary + kept
                for word in distinct_words(Counter(letters), [], len(letters)):
                    for letter in ordinary:
                        start = word.index(letter) + 1
                        stop = word.index(letter, start)
                        if any(x < letter for x in word[start:stop]):
                            break
                    else:
                        histogram[sum(a > b for a, b in zip(word, word[1:]))] += 1
            observed = fmpz_poly([histogram[j] for j in range(max(histogram)+1)])
            require(observed == polynomials[k, i], (k, i, "word enumeration"))
            total += sum(histogram.values())
    print(f"Direct word enumeration through order {limit}: {total:,} admissible words.")


def check_spectral_identity(polynomials, limit):
    # Compare Q_N(x,c(1-x)) to coefficients of the original quadratic node product.
    checks = 0
    for n in range(1, limit + 1):
        for c in (-3, -1, 0, 1, 4):
            q = sum(polynomials[n-h, n-2*h] * (c*(1-X))**h for h in range(n//2+1))
            coeff = [1] + [0] * n
            observed = [0]
            for j in range(1, 2*n + 2):
                for k in range(1, n+1):
                    coeff[k] += j*coeff[k-1]
                    if k >= 2:
                        coeff[k] += c*j*j*coeff[k-2]
                observed.append(coeff[n])
            numerator = [sum((-1)**l * comb(2*n+1, l) * observed[m-l]
                             for l in range(m+1)) for m in range(2*n+2)]
            require(fmpz_poly(numerator) == X*q, (n, c, "spectral identity"))
            checks += 1
    print(f"Independent quadratic node-product comparisons: {checks}.")


def check_archive():
    seen = Counter()
    columns = roots = 0
    paths = sorted(ROOT.glob("第*轮/*证书-k*.json"))
    # Other types of certificates may coexist in development trees.
    paths = [p for p in paths if p.name.startswith(("负实轴整数证书-", "实际单根符号证书-"))]
    for path in paths:
        report = json.loads(path.read_text())
        rows = report["rows"]
        span = report.get("orders", [1, report.get("through")])
        require([r["k"] for r in rows] == list(range(span[0], span[1]+1)), path.name)
        require(report["polynomials"] == sum(r["polynomials"] for r in rows), path.name)
        require(report["distinct_negative_roots"] == sum(r["distinct_negative_roots"] for r in rows), path.name)
        for row in rows:
            k = row["k"]
            require(row["polynomials"] == k+1, k)
            require(row["distinct_negative_roots"] == (k+1)*(3*k-2)//2, k)
            seen[k] += 1
        columns += report["polynomials"]
        roots += report["distinct_negative_roots"]
    require(len(paths) == 11 and seen == Counter(range(1, 417)), "Row coverage")
    require((columns, roots) == (87152, 36168496), "Aggregate count")
    print(f"Archive summaries: {len(paths)} files, {len(seen)} rows, {columns} columns, {roots} roots.")


if __name__ == "__main__":
    small = check_definition(12)
    check_descent_words(small)
    check_spectral_identity(small, 12)
    check_archive()
