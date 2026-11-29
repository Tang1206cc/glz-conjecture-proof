"""Rebuild dyadic sign-change witnesses for the finite GLZ interior (python-flint).

One row contains k, the first deleted index, a list of positive dyadics m/2^e
strictly increasing to one, and a hexadecimal selection mask for each column.
Bit positions run from zero through the forward grid, one, and the reversed
reciprocals. Each selected point represents the negative of that magnitude.
The sign decisions used to choose the masks are untrusted.
"""
import argparse
from pathlib import Path
import sys

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "第七轮"))
from verify_negative_axis import ONE, ZERO, insert
from verify_real_root_signs import negative_root_count, sample_grid


def dyadic_grid(k, bits):
    dyadics, points = [], []
    for x in sample_grid(4*k + 4):
        numerator, power = (-x).man_exp()
        removed = max(0, int(numerator).bit_length() - bits)
        numerator = int(numerator) >> removed
        power = int(power) + removed
        while numerator % 2 == 0:
            numerator //= 2
            power += 1
        if power >= 0:
            raise ArithmeticError("Grid point outside (0,1)")
        dyadics.append((numerator, -power))
        points.append(-arb((numerator, power)))
    if not all(a > b for a, b in zip(points, points[1:])):
        raise ArithmeticError("Grid ordering failed")
    return dyadics, points


def certify_row(k, row, first, bits):
    with ctx.workprec(max(128, 3*k)):
        dyadics, points = dyadic_grid(k, bits)
        masks = []
        for i in range(first, k):
            poly = row[i]
            degree = 2*k-i-1
            if poly.degree() != degree or poly[0] <= 0:
                raise ArithmeticError(f"Invalid column {(k,i)}")
            _, signs = negative_root_count(poly, points, adaptive=True)
            # The last entry represents infinity. Use only actual finite points.
            mask, previous, selected = 0, 0, 0
            for index, sign in enumerate(signs[:-1]):
                if sign and sign != previous:
                    mask |= 1 << index
                    selected += 1
                    previous = sign
            if selected != degree + 1:
                raise ValueError(f"{selected-1}/{degree} finite changes at {(k,i)}")
            masks.append(mask)
    return (f"{k} {first}\n"
            + " ".join(f"{m}/{e}" for m,e in dyadics) + "\n"
            + " ".join(format(mask, "x") for mask in masks) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("output", type=Path, help="directory for the sixteen-order witness files")
    ap.add_argument("--first", type=int, default=17)
    ap.add_argument("--last", type=int, default=398)
    args = ap.parse_args()
    if not 17 <= args.first <= args.last <= 398:
        ap.error("require 17 ≤ first ≤ last ≤ 398")
    args.output.mkdir(parents=True, exist_ok=True)
    row = {0: ONE}
    columns = 0
    records = []
    group_start = args.first
    for k in range(1, args.last+1):
        first = max(0, 2*k-399)
        row = {i: insert(insert(row.get(i,ZERO), 3*k-i-3) + row.get(i-1,ZERO), 3*k-i-2)
               for i in range(first, k+1)}
        if k < args.first:
            continue
        first = max(1, first)
        for bits in (16, 32, 80):
            try:
                records.append(certify_row(k, row, first, bits))
                break
            except ValueError:
                if bits == 80:
                    raise
        columns += k-first
        if k-group_start == 15 or k == args.last:
            path = args.output / f"probes-{group_start:03}-{k:03}.txt"
            temporary = path.with_suffix(".txt.partial")
            temporary.write_text("".join(records), encoding="ascii")
            temporary.replace(path)
            records.clear()
            group_start = k+1
            print(f"order {k}, {columns} columns", flush=True)


if __name__ == "__main__":
    main()
