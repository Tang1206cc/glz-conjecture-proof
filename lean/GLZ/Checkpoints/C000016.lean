module

public import GLZ.RowCheckpoint
meta import GLZ.CheckpointLiteral

/-! Coefficients are proposed at elaboration and checked one recurrence step at
a time against the previous order. -/

@[expose] public section

namespace GLZ.Checkpoints

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def row0 : List (List ℤ) := glz_coefficients% 0

theorem valid0 : Rows.table 0 = row0 := rfl

def row1 : List (List ℤ) := glz_coefficients% 1

theorem valid1 : Rows.table 1 = row1 :=
  (congrArg (Rows.next 0) valid0).trans (by decide +kernel)

def row2 : List (List ℤ) := glz_coefficients% 2

theorem valid2 : Rows.table 2 = row2 :=
  (congrArg (Rows.next 1) valid1).trans (by decide +kernel)

def row3 : List (List ℤ) := glz_coefficients% 3

theorem valid3 : Rows.table 3 = row3 :=
  (congrArg (Rows.next 2) valid2).trans (by decide +kernel)

def row4 : List (List ℤ) := glz_coefficients% 4

theorem valid4 : Rows.table 4 = row4 :=
  (congrArg (Rows.next 3) valid3).trans (by decide +kernel)

def row5 : List (List ℤ) := glz_coefficients% 5

theorem valid5 : Rows.table 5 = row5 :=
  (congrArg (Rows.next 4) valid4).trans (by decide +kernel)

def row6 : List (List ℤ) := glz_coefficients% 6

theorem valid6 : Rows.table 6 = row6 :=
  (congrArg (Rows.next 5) valid5).trans (by decide +kernel)

def row7 : List (List ℤ) := glz_coefficients% 7

theorem valid7 : Rows.table 7 = row7 :=
  (congrArg (Rows.next 6) valid6).trans (by decide +kernel)

def row8 : List (List ℤ) := glz_coefficients% 8

theorem valid8 : Rows.table 8 = row8 :=
  (congrArg (Rows.next 7) valid7).trans (by decide +kernel)

def row9 : List (List ℤ) := glz_coefficients% 9

theorem valid9 : Rows.table 9 = row9 :=
  (congrArg (Rows.next 8) valid8).trans (by decide +kernel)

def row10 : List (List ℤ) := glz_coefficients% 10

theorem valid10 : Rows.table 10 = row10 :=
  (congrArg (Rows.next 9) valid9).trans (by decide +kernel)

def row11 : List (List ℤ) := glz_coefficients% 11

theorem valid11 : Rows.table 11 = row11 :=
  (congrArg (Rows.next 10) valid10).trans (by decide +kernel)

def row12 : List (List ℤ) := glz_coefficients% 12

theorem valid12 : Rows.table 12 = row12 :=
  (congrArg (Rows.next 11) valid11).trans (by decide +kernel)

def row13 : List (List ℤ) := glz_coefficients% 13

theorem valid13 : Rows.table 13 = row13 :=
  (congrArg (Rows.next 12) valid12).trans (by decide +kernel)

def row14 : List (List ℤ) := glz_coefficients% 14

theorem valid14 : Rows.table 14 = row14 :=
  (congrArg (Rows.next 13) valid13).trans (by decide +kernel)

def row15 : List (List ℤ) := glz_coefficients% 15

theorem valid15 : Rows.table 15 = row15 :=
  (congrArg (Rows.next 14) valid14).trans (by decide +kernel)

def row16 : List (List ℤ) := glz_coefficients% 16

theorem valid16 : Rows.table 16 = row16 :=
  (congrArg (Rows.next 15) valid15).trans (by decide +kernel)

end GLZ.Checkpoints
