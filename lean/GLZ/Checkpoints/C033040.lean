module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C025032
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row33 : List (List ℤ) := glz_coefficients% 33

theorem valid33 : Rows.table 33 = row33 :=
  (congrArg (Rows.next 32) valid32).trans (by decide +kernel)

def row34 : List (List ℤ) := glz_coefficients% 34

theorem valid34 : Rows.table 34 = row34 :=
  (congrArg (Rows.next 33) valid33).trans (by decide +kernel)

def row35 : List (List ℤ) := glz_coefficients% 35

theorem valid35 : Rows.table 35 = row35 :=
  (congrArg (Rows.next 34) valid34).trans (by decide +kernel)

def row36 : List (List ℤ) := glz_coefficients% 36

theorem valid36 : Rows.table 36 = row36 :=
  (congrArg (Rows.next 35) valid35).trans (by decide +kernel)

def row37 : List (List ℤ) := glz_coefficients% 37

theorem valid37 : Rows.table 37 = row37 :=
  (congrArg (Rows.next 36) valid36).trans (by decide +kernel)

def row38 : List (List ℤ) := glz_coefficients% 38

theorem valid38 : Rows.table 38 = row38 :=
  (congrArg (Rows.next 37) valid37).trans (by decide +kernel)

def row39 : List (List ℤ) := glz_coefficients% 39

theorem valid39 : Rows.table 39 = row39 :=
  (congrArg (Rows.next 38) valid38).trans (by decide +kernel)

def row40 : List (List ℤ) := glz_coefficients% 40

theorem valid40 : Rows.table 40 = row40 :=
  (congrArg (Rows.next 39) valid39).trans (by decide +kernel)

end GLZ.Checkpoints
