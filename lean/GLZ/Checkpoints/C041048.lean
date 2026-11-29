module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C033040
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row41 : List (List ℤ) := glz_coefficients% 41

theorem valid41 : Rows.table 41 = row41 :=
  (congrArg (Rows.next 40) valid40).trans (by decide +kernel)

def row42 : List (List ℤ) := glz_coefficients% 42

theorem valid42 : Rows.table 42 = row42 :=
  (congrArg (Rows.next 41) valid41).trans (by decide +kernel)

def row43 : List (List ℤ) := glz_coefficients% 43

theorem valid43 : Rows.table 43 = row43 :=
  (congrArg (Rows.next 42) valid42).trans (by decide +kernel)

def row44 : List (List ℤ) := glz_coefficients% 44

theorem valid44 : Rows.table 44 = row44 :=
  (congrArg (Rows.next 43) valid43).trans (by decide +kernel)

def row45 : List (List ℤ) := glz_coefficients% 45

theorem valid45 : Rows.table 45 = row45 :=
  (congrArg (Rows.next 44) valid44).trans (by decide +kernel)

def row46 : List (List ℤ) := glz_coefficients% 46

theorem valid46 : Rows.table 46 = row46 :=
  (congrArg (Rows.next 45) valid45).trans (by decide +kernel)

def row47 : List (List ℤ) := glz_coefficients% 47

theorem valid47 : Rows.table 47 = row47 :=
  (congrArg (Rows.next 46) valid46).trans (by decide +kernel)

def row48 : List (List ℤ) := glz_coefficients% 48

theorem valid48 : Rows.table 48 = row48 :=
  (congrArg (Rows.next 47) valid47).trans (by decide +kernel)

end GLZ.Checkpoints
