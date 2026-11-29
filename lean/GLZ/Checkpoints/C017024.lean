module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C000016
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row17 : List (List ℤ) := glz_coefficients% 17

theorem valid17 : Rows.table 17 = row17 :=
  (congrArg (Rows.next 16) valid16).trans (by decide +kernel)

def row18 : List (List ℤ) := glz_coefficients% 18

theorem valid18 : Rows.table 18 = row18 :=
  (congrArg (Rows.next 17) valid17).trans (by decide +kernel)

def row19 : List (List ℤ) := glz_coefficients% 19

theorem valid19 : Rows.table 19 = row19 :=
  (congrArg (Rows.next 18) valid18).trans (by decide +kernel)

def row20 : List (List ℤ) := glz_coefficients% 20

theorem valid20 : Rows.table 20 = row20 :=
  (congrArg (Rows.next 19) valid19).trans (by decide +kernel)

def row21 : List (List ℤ) := glz_coefficients% 21

theorem valid21 : Rows.table 21 = row21 :=
  (congrArg (Rows.next 20) valid20).trans (by decide +kernel)

def row22 : List (List ℤ) := glz_coefficients% 22

theorem valid22 : Rows.table 22 = row22 :=
  (congrArg (Rows.next 21) valid21).trans (by decide +kernel)

def row23 : List (List ℤ) := glz_coefficients% 23

theorem valid23 : Rows.table 23 = row23 :=
  (congrArg (Rows.next 22) valid22).trans (by decide +kernel)

def row24 : List (List ℤ) := glz_coefficients% 24

theorem valid24 : Rows.table 24 = row24 :=
  (congrArg (Rows.next 23) valid23).trans (by decide +kernel)

end GLZ.Checkpoints
