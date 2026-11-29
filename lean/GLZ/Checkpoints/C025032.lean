module

public import GLZ.RowCheckpoint
public import GLZ.Checkpoints.C017024
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row25 : List (List ℤ) := glz_coefficients% 25

theorem valid25 : Rows.table 25 = row25 :=
  (congrArg (Rows.next 24) valid24).trans (by decide +kernel)

def row26 : List (List ℤ) := glz_coefficients% 26

theorem valid26 : Rows.table 26 = row26 :=
  (congrArg (Rows.next 25) valid25).trans (by decide +kernel)

def row27 : List (List ℤ) := glz_coefficients% 27

theorem valid27 : Rows.table 27 = row27 :=
  (congrArg (Rows.next 26) valid26).trans (by decide +kernel)

def row28 : List (List ℤ) := glz_coefficients% 28

theorem valid28 : Rows.table 28 = row28 :=
  (congrArg (Rows.next 27) valid27).trans (by decide +kernel)

def row29 : List (List ℤ) := glz_coefficients% 29

theorem valid29 : Rows.table 29 = row29 :=
  (congrArg (Rows.next 28) valid28).trans (by decide +kernel)

def row30 : List (List ℤ) := glz_coefficients% 30

theorem valid30 : Rows.table 30 = row30 :=
  (congrArg (Rows.next 29) valid29).trans (by decide +kernel)

def row31 : List (List ℤ) := glz_coefficients% 31

theorem valid31 : Rows.table 31 = row31 :=
  (congrArg (Rows.next 30) valid30).trans (by decide +kernel)

def row32 : List (List ℤ) := glz_coefficients% 32

theorem valid32 : Rows.table 32 = row32 :=
  (congrArg (Rows.next 31) valid31).trans (by decide +kernel)

end GLZ.Checkpoints
