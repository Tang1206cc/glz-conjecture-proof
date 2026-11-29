"""Emit the Lean entry points for a consecutive range of compact row certificates."""

import argparse
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]


def source(k):
    previous = k - 1
    block = 17 + 16 * ((k - 17) // 16)
    first = f"probes-{block:03}-{min(block + 15, 398):03}.txt"
    predecessor = (
        "((Rows.clipped_eq_small (by decide : 2*80 < 400)).trans valid80)"
        if k == 81
        else f"clipped{previous}"
    )
    return f'''module

public import GLZ.Checked.Order{previous:03}
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row{k} : List (List ℤ) := glz_next_row% {previous} from row{previous}

theorem clipped{k} : Rows.clipped {k} = row{k} :=
  (congrArg (Rows.clippedNext {previous}) {predecessor}).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order {k} from (include_str ".."/".."/"data"/"{first}") with Checkpoints.row{k} using Checkpoints.clipped{k}

end GLZ.Checked
'''


def checkpoint_source(k, split_from):
    previous = k - 1
    if k == split_from:
        imported = f"GLZ.Checked.Order{previous:03}"
        row = f"GLZ.Checkpoints.row{previous}"
        proof = f"GLZ.Checkpoints.clipped{previous}"
    else:
        imported = f"GLZ.Checkpoints.Row{previous:03}"
        row = f"row{previous}"
        proof = f"clipped{previous}"
    return f'''module

public import {imported}
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row{k} : List (List ℤ) := glz_next_row% {previous} from {row}

glz_check_next {previous} from {row} as row{k}

theorem clipped{k} : Rows.clipped {k} = row{k} :=
  (congrArg (Rows.clippedNext {previous}) {proof}).trans nextRow{k}

end GLZ.CompactRows
'''


def independent_source(k, batched=False):
    block = 17 + 16 * ((k - 17) // 16)
    data = f"probes-{block:03}-{min(block + 15, 398):03}.txt"
    checker = "ReadBatchColumns" if batched else "ReadColumns"
    namespace = "Batched" if batched else "Independent"
    command = "glz_read_order_batched" if batched else "glz_read_order"
    return f'''module

public import GLZ.Checkpoints.Row{k:03}
meta import GLZ.{checker}

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.{namespace}

{command} {k} from (include_str ".."/".."/"data"/"{data}") with CompactRows.row{k} using CompactRows.clipped{k}

end GLZ.{namespace}
'''


def write_source(path, text):
    if path.exists():
        if path.read_text() != text:
            raise SystemExit(f"Existing Lean source differs: {path}")
        return
    path.write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument(
        "--split-from",
        type=int,
        help="separate coefficient checkpoints from sign verification, anchored at the preceding checked order",
    )
    parser.add_argument(
        "--batched",
        action="store_true",
        help="emit a grouped modular sign checker for each order without replacing existing entry points",
    )
    args = parser.parse_args()
    if not 81 <= args.first <= args.last <= 398:
        parser.error("expected 81 <= first <= last <= 398")
    if args.split_from is not None and not 82 <= args.split_from <= args.first:
        parser.error("expected 82 <= split-from <= first")
    if args.batched and args.split_from is None:
        parser.error("--batched requires --split-from")
    for k in range(args.first, args.last + 1):
        if args.split_from is None:
            write_source(BASE / "GLZ" / "Checked" / f"Order{k:03}.lean", source(k))
        else:
            write_source(
                BASE / "GLZ" / "Checkpoints" / f"Row{k:03}.lean",
                checkpoint_source(k, args.split_from),
            )
            prefix = "Batched" if args.batched else "Independent"
            write_source(
                BASE / "GLZ" / "Checked" / f"{prefix}{k:03}.lean",
                independent_source(k, args.batched),
            )


if __name__ == "__main__":
    main()
