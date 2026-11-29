module

public import GLZ.RationalIntervals
public import Mathlib.Analysis.Complex.Exponential

/-! A rational enclosure of the real exponential on [-2,2]. The
Taylor sum uses rounded Horner steps so denominators stay small. -/

@[expose] public section

namespace GLZ.RationalIntervals

open Finset

def dyadicLower (bits : ℕ) (r : ℚ) : ℚ := -dyadicUpper bits (-r)

theorem dyadicLower_le (bits : ℕ) (r : ℚ) : dyadicLower bits r ≤ r := by
  simpa [dyadicLower] using neg_le_neg (le_dyadicUpper bits (-r))

def Interval.roundAt (A : Interval) (bits : ℕ) : Interval :=
  ⟨dyadicLower bits A.lower,dyadicUpper bits A.upper⟩

theorem roundAt_contains (bits : ℕ) {A : Interval} {x : ℝ} (h : A.Contains x) :
    (A.roundAt bits).Contains x :=
  ⟨((Rat.cast_le (K := ℝ)).mpr (dyadicLower_le bits A.lower)).trans h.1,
    h.2.trans ((Rat.cast_le (K := ℝ)).mpr (le_dyadicUpper bits A.upper))⟩

def expNearInterval (X : Interval) : ℕ → Interval → Interval
  | 0, R => R
  | n+1, R =>
      expNearInterval X n (((point 1).add ((X.div (point ((n+1:ℕ):ℚ))).mul R)).roundAt 52)

theorem expNearInterval_contains {X R : Interval} {x r : ℝ} (hx : X.Contains x)
    (hr : R.Contains r) (n : ℕ) : (expNearInterval X n R).Contains (Real.expNear n x r) := by
  induction n generalizing R r with
  | zero => simpa only [expNearInterval,Real.expNear_zero] using hr
  | succ n IH =>
    rw [expNearInterval,Real.expNear_succ]
    have hi : 0 < (point ((n+1:ℕ):ℚ)).lower := by unfold point; positivity
    have H : (point ((n+1:ℕ):ℚ)).Contains ((n:ℝ)+1) := by
      have J : (↑(((n+1:ℕ):ℚ)):ℝ) = ((n:ℝ)+1) := by
        rw [Rat.cast_natCast,Nat.cast_succ]
      rw [← J]
      exact point_contains _
    have q := div_contains hx H hi
    have a := roundAt_contains 52 (add_contains (point_contains 1) (mul_contains q hr))
    simpa only [Rat.cast_natCast,Rat.cast_one,Nat.cast_add,Nat.cast_one] using IH a

def expError : ℚ := 1/100000000000000

def expPoint (q : ℚ) : Interval :=
  let p := expNearInterval ((point (q/4)).roundAt 52) 13 (point 1)
  ⟨(max 0 (p.lower-expError))^4,(max 0 (p.upper+expError))^4⟩

theorem expPoint_contains {q : ℚ} (hq : |q| ≤ 2) :
    (expPoint q).Contains (Real.exp (q:ℝ)) := by
  let x : ℝ := q
  let u := x/4
  let P := expNearInterval ((point (q/4)).roundAt 52) 13 (point 1)
  have X : |x| ≤ 2 := by
    change |(q:ℝ)| ≤ 2
    exact_mod_cast hq
  have U : |u| ≤ 1/2 := by
    unfold u
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith
  have H := Real.exp_bound (x := u) (n := 14) (U.trans (by norm_num)) (by norm_num)
  have e : |u|^14*(((14:ℕ).succ:ℝ)/(((14:ℕ).factorial:ℝ)*14)) ≤ (expError:ℝ) := by
    have V := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) U 14)
      (show 0 ≤ (((14:ℕ).succ:ℝ)/(((14:ℕ).factorial:ℝ)*14)) by positivity)
    exact V.trans (by norm_num [expError,Nat.factorial])
  have hNear : Real.expNear 13 u 1 = ∑ k ∈ range 14, u^k/(k.factorial:ℝ) := by
    rw [Real.expNear,mul_one]
    symm
    exact sum_range_succ (fun k : ℕ => u^k/(k.factorial:ℝ)) 13
  have pp : P.Contains (Real.expNear 13 u 1) := by
    have q₀ : (↑(q/4:ℚ):ℝ) = u := by unfold u x; push_cast; rfl
    have p₀ := roundAt_contains 52 (point_contains (q/4))
    rw [q₀] at p₀
    simpa only [P,Rat.cast_one] using expNearInterval_contains p₀ (point_contains 1) 13
  have H' : |Real.exp u-Real.expNear 13 u 1| ≤ (expError:ℝ) := by
    rw [hNear]
    exact H.trans e
  have l : max (0:ℝ) ((P.lower:ℝ)-(expError:ℝ)) ≤ Real.exp u :=
    max_le (Real.exp_pos _).le (by linarith only [(abs_le.mp H').1,pp.1])
  have r : Real.exp u ≤ max (0:ℝ) ((P.upper:ℝ)+(expError:ℝ)) :=
    (show Real.exp u ≤ (P.upper:ℝ)+(expError:ℝ) by linarith only [(abs_le.mp H').2,pp.2]).trans
      (le_max_right _ _)
  have W : Real.exp x = (Real.exp u)^4 := by
    rw [← Real.exp_nat_mul u 4]
    congr 1
    unfold u
    push_cast
    ring
  change (↑((max 0 (P.lower-expError))^4):ℝ) ≤ Real.exp x ∧
    Real.exp x ≤ (↑((max 0 (P.upper+expError))^4):ℝ)
  push_cast
  rw [W]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) l 4,pow_le_pow_left₀ (Real.exp_pos _).le r 4⟩

def Interval.exp (A : Interval) : Interval := ⟨(expPoint A.lower).lower,(expPoint A.upper).upper⟩

theorem exp_contains {A : Interval} {x : ℝ} (hx : A.Contains x)
    (hl : |A.lower| ≤ 2) (hu : |A.upper| ≤ 2) :
    A.exp.Contains (Real.exp x) :=
  ⟨(expPoint_contains hl).1.trans (Real.exp_le_exp.mpr hx.1),
    (Real.exp_le_exp.mpr hx.2).trans (expPoint_contains hu).2⟩

end GLZ.RationalIntervals
