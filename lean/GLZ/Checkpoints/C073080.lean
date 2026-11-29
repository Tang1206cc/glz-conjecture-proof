module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C065072
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row73 : List (List ℤ) := glz_coefficients% 73

theorem valid73 : Rows.table 73 = row73 :=
  (congrArg (Rows.next 72) valid72).trans (by decide +kernel)

def row74 : List (List ℤ) := glz_coefficients% 74

theorem valid74 : Rows.table 74 = row74 :=
  (congrArg (Rows.next 73) valid73).trans (by decide +kernel)

def row75 : List (List ℤ) := glz_coefficients% 75

theorem valid75 : Rows.table 75 = row75 :=
  (congrArg (Rows.next 74) valid74).trans (by decide +kernel)

def row76 : List (List ℤ) := glz_coefficients% 76

theorem valid76 : Rows.table 76 = row76 :=
  (congrArg (Rows.next 75) valid75).trans (by decide +kernel)

def row77 : List (List ℤ) := glz_coefficients% 77

theorem valid77 : Rows.table 77 = row77 :=
  (congrArg (Rows.next 76) valid76).trans (by decide +kernel)

def row78 : List (List ℤ) := glz_coefficients% 78

theorem valid78 : Rows.table 78 = row78 :=
  (congrArg (Rows.next 77) valid77).trans (by decide +kernel)

def row79 : List (List ℤ) := glz_coefficients% 79

theorem valid79 : Rows.table 79 = row79 :=
  (congrArg (Rows.next 78) valid78).trans (by decide +kernel)

def row80 : List (List ℤ) := glz_coefficients% 80

theorem valid80 : Rows.table 80 = row80 :=
  (congrArg (Rows.next 79) valid79).trans (by decide +kernel)

end GLZ.Checkpoints
