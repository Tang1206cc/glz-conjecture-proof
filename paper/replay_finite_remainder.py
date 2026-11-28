"""Regenerate the columns needed below the analytic threshold N = 400.

Run without Python optimization. Run the archive's integer check through
k = 64 separately. The default upper bound here is the full remainder.
"""
import argparse
from multiprocessing import get_context
from pathlib import Path
import sys

from flint import ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "第七轮"))
from verify_negative_axis import ONE, ZERO, insert
from verify_real_root_signs import initialize_worker, sample_grid, verify_worker_column


def replay(max_n, workers):
    if ctx.threads != 1 and workers > 1:
        raise ValueError("Forked workers require single-threaded FLINT")
    previous = [ONE]
    counts = []
    for k in range(1, max_n + 1):
        first = max(0, 2*k - max_n)
        row = [ZERO] * first
        for i in range(first, k+1):
            keep = previous[i] if i < k else ZERO
            delete = previous[i-1] if i else ZERO
            length = 3*k - i
            row.append(insert(insert(keep, length-3) + delete, length-2))
        previous = row
        if k <= 64:
            continue
        grid = sample_grid(4*k + 4)
        args = (k, row, grid, max(128, 3*k), True)
        indices = range(first, k+1)
        if workers == 1:
            initialize_worker(*args)
            results = map(verify_worker_column, indices)
            root_count = sum(count for count, _ in results)
        else:
            with get_context("fork").Pool(workers, initializer=initialize_worker, initargs=args) as pool:
                root_count = sum(count for count, _ in pool.imap_unordered(verify_worker_column, indices, chunksize=8))
        expected = sum(2*k-i-1 for i in indices)
        if root_count != expected:
            raise ArithmeticError(f"Row {k}: {root_count} certified roots, expected {expected}")
        counts.append((len(indices), root_count))
        if k % 16 == 0 or k == max_n:
            print(f"Verified through order {k}.", flush=True)
    columns = sum(n for n, _ in counts)
    roots = sum(n for _, n in counts)
    # Independent tally by diagonal. Diagonal N contains floor(N/2)+1 columns.
    full_columns = sum(n//2+1 for n in range(1, max_n+1))
    full_roots = sum((n//2+1)*(n-1) for n in range(1, max_n+1))
    low = [(k, i) for k in range(1, 65) for i in range(k+1) if 2*k-i <= max_n]
    if (columns+len(low), roots+sum(2*k-i-1 for k,i in low)) != (full_columns, full_roots):
        raise ArithmeticError("Order and diagonal counts disagree")
    print(f"Arb replay: {columns:,} columns, {roots:,} distinct negative roots.")
    print(f"Including the integer segment: {full_columns:,} columns, {full_roots:,} roots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=399, choices=range(65, 400), metavar="65..399")
    parser.add_argument("--workers", type=int, default=1, help="Use fork on macOS or Linux for multiple workers")
    args = parser.parse_args()
    if args.workers < 1 or not __debug__:
        parser.error("Use at least one worker and run with assertions enabled")
    replay(args.max_n, args.workers)
