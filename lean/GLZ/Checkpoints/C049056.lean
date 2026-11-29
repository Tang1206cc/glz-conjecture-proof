module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C041048
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row49 : List (List ℤ) := glz_coefficients% 49

theorem valid49 : Rows.table 49 = row49 :=
  (congrArg (Rows.next 48) valid48).trans (by decide +kernel)

def row50 : List (List ℤ) := glz_coefficients% 50

theorem valid50 : Rows.table 50 = row50 :=
  (congrArg (Rows.next 49) valid49).trans (by decide +kernel)

def row51 : List (List ℤ) := glz_coefficients% 51

theorem valid51 : Rows.table 51 = row51 :=
  (congrArg (Rows.next 50) valid50).trans (by decide +kernel)

def row52 : List (List ℤ) := glz_coefficients% 52

theorem valid52 : Rows.table 52 = row52 :=
  (congrArg (Rows.next 51) valid51).trans (by decide +kernel)

def row53 : List (List ℤ) := glz_coefficients% 53

theorem valid53 : Rows.table 53 = row53 :=
  (congrArg (Rows.next 52) valid52).trans (by decide +kernel)

def row54 : List (List ℤ) := glz_coefficients% 54

theorem valid54 : Rows.table 54 = row54 :=
  (congrArg (Rows.next 53) valid53).trans (by decide +kernel)

def row55 : List (List ℤ) := glz_coefficients% 55

theorem valid55 : Rows.table 55 = row55 :=
  (congrArg (Rows.next 54) valid54).trans (by decide +kernel)

def row56 : List (List ℤ) := glz_coefficients% 56

theorem valid56 : Rows.table 56 = row56 :=
  (congrArg (Rows.next 55) valid55).trans (by decide +kernel)

end GLZ.Checkpoints
