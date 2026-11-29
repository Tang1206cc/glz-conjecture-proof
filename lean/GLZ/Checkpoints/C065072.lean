module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C057064
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row65 : List (List ℤ) := glz_coefficients% 65

theorem valid65 : Rows.table 65 = row65 :=
  (congrArg (Rows.next 64) valid64).trans (by decide +kernel)

def row66 : List (List ℤ) := glz_coefficients% 66

theorem valid66 : Rows.table 66 = row66 :=
  (congrArg (Rows.next 65) valid65).trans (by decide +kernel)

def row67 : List (List ℤ) := glz_coefficients% 67

theorem valid67 : Rows.table 67 = row67 :=
  (congrArg (Rows.next 66) valid66).trans (by decide +kernel)

def row68 : List (List ℤ) := glz_coefficients% 68

theorem valid68 : Rows.table 68 = row68 :=
  (congrArg (Rows.next 67) valid67).trans (by decide +kernel)

def row69 : List (List ℤ) := glz_coefficients% 69

theorem valid69 : Rows.table 69 = row69 :=
  (congrArg (Rows.next 68) valid68).trans (by decide +kernel)

def row70 : List (List ℤ) := glz_coefficients% 70

theorem valid70 : Rows.table 70 = row70 :=
  (congrArg (Rows.next 69) valid69).trans (by decide +kernel)

def row71 : List (List ℤ) := glz_coefficients% 71

theorem valid71 : Rows.table 71 = row71 :=
  (congrArg (Rows.next 70) valid70).trans (by decide +kernel)

def row72 : List (List ℤ) := glz_coefficients% 72

theorem valid72 : Rows.table 72 = row72 :=
  (congrArg (Rows.next 71) valid71).trans (by decide +kernel)

end GLZ.Checkpoints
