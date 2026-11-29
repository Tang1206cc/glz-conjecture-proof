module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C049056
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row57 : List (List ℤ) := glz_coefficients% 57

theorem valid57 : Rows.table 57 = row57 :=
  (congrArg (Rows.next 56) valid56).trans (by decide +kernel)

def row58 : List (List ℤ) := glz_coefficients% 58

theorem valid58 : Rows.table 58 = row58 :=
  (congrArg (Rows.next 57) valid57).trans (by decide +kernel)

def row59 : List (List ℤ) := glz_coefficients% 59

theorem valid59 : Rows.table 59 = row59 :=
  (congrArg (Rows.next 58) valid58).trans (by decide +kernel)

def row60 : List (List ℤ) := glz_coefficients% 60

theorem valid60 : Rows.table 60 = row60 :=
  (congrArg (Rows.next 59) valid59).trans (by decide +kernel)

def row61 : List (List ℤ) := glz_coefficients% 61

theorem valid61 : Rows.table 61 = row61 :=
  (congrArg (Rows.next 60) valid60).trans (by decide +kernel)

def row62 : List (List ℤ) := glz_coefficients% 62

theorem valid62 : Rows.table 62 = row62 :=
  (congrArg (Rows.next 61) valid61).trans (by decide +kernel)

def row63 : List (List ℤ) := glz_coefficients% 63

theorem valid63 : Rows.table 63 = row63 :=
  (congrArg (Rows.next 62) valid62).trans (by decide +kernel)

def row64 : List (List ℤ) := glz_coefficients% 64

theorem valid64 : Rows.table 64 = row64 :=
  (congrArg (Rows.next 63) valid63).trans (by decide +kernel)

end GLZ.Checkpoints
