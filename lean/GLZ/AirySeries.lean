module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Cast.Order

/-! Certified signs and lower bounds for the two Airy series at four
rational turning coordinates. The recurrence is the coefficient recurrence
of y'' + x*y = 0, with orders congruent to zero and one modulo three. -/

@[expose] public section

namespace GLZ.AirySeries

open Finset

/-- Four test coordinates, in increasing order. -/
def coordinateQ (i : Fin 4) : ℚ := ![13/4, 241/50, 6163/1000, 1843/250] i

noncomputable def coordinate (i : Fin 4) : ℝ := (coordinateQ i : ℝ)

private def termQ (j : ℕ) (x : ℚ) : ℕ → ℚ
  | 0 => x^j
  | n+1 => -termQ j x n*x^3/((j+3*(n+1):ℕ)*((j+3*(n+1)-1:ℕ):ℚ))

noncomputable def term (j : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x^j
  | n+1 => -term j x n*x^3/((j+3*(n+1):ℕ)*((j+3*(n+1)-1:ℕ):ℝ))

/-- Value of one of the two Airy series with unit initial coefficient. -/
noncomputable def fundamental (j : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, term j x n

private theorem term_cast (j : ℕ) (x : ℚ) (n : ℕ) :
    (termQ j x n : ℝ) = term j (x:ℝ) n := by
  induction n with
  | zero => simp [termQ, term]
  | succ n ih =>
    rw [termQ, term]
    push_cast
    rw [ih]

private theorem ratio_bound (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (h8 : x ≤ 8)
    {n : ℕ} (hn : 12 ≤ n) : ‖term j x (n+1)‖ ≤ ‖term j x n‖*(1/2) := by
  let A := ((j+3*(n+1):ℕ):ℝ)
  let B := ((j+3*(n+1)-1:ℕ):ℝ)
  have a : 39 ≤ A := by
    dsimp only [A]
    exact_mod_cast (show 39 ≤ j+3*(n+1) by omega)
  have b : 38 ≤ B := by
    dsimp only [B]
    exact_mod_cast (show 38 ≤ j+3*(n+1)-1 by omega)
  have p : 0 < A*B := mul_pos (by linarith) (by linarith)
  have d : (1024:ℝ) ≤ A*B := by nlinarith [mul_nonneg (show 0 ≤ A-39 by linarith) (show 0 ≤ B-38 by linarith)]
  have z : x^3/(A*B) ≤ 1/2 := by
    apply (div_le_iff₀ p).mpr
    linarith [pow_le_pow_left₀ hx h8 3]
  rw [term, norm_div, norm_mul, norm_neg, Real.norm_eq_abs (x^3), abs_of_nonneg (pow_nonneg hx _)]
  change ‖term j x n‖*x^3/‖A*B‖ ≤ _
  rw [Real.norm_of_nonneg p.le, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left z (norm_nonneg _)

private theorem tail_majorized (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (h8 : x ≤ 8) (n : ℕ) :
    ‖term j x (n+32)‖ ≤ ‖term j x 32‖*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+32 = n+32+1 by omega, pow_succ, ← mul_assoc]
    exact (ratio_bound j hx h8 (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

private theorem partial_error (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (h8 : x ≤ 8) :
    |fundamental j x - (∑ n ∈ range 32, term j x n)| ≤ 2*|term j x 32| := by
  have g : HasSum (fun n : ℕ => ‖term j x 32‖*(1/2:ℝ)^n) (2*‖term j x 32‖) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)).mul_left
      ‖term j x 32‖
    convert h using 1
    ring
  have s := g.summable.of_norm_bounded (tail_majorized j hx h8)
  have ts := tsum_of_norm_bounded g (tail_majorized j hx h8)
  have h := (summable_nat_add_iff 32).mp s
  rw [fundamental, ← h.sum_add_tsum_nat_add 32, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs] using ts

private theorem coordinateQ_mono : StrictMono coordinateQ := by
  intro i j h
  fin_cases i <;> fin_cases j <;> revert h <;> decide +kernel

theorem coordinate_pos (i : Fin 4) : 0 < coordinate i := by
  have h : 0 < coordinateQ i := by fin_cases i <;> decide +kernel
  exact Rat.cast_pos.mpr h

theorem coordinate_lt_eight (i : Fin 4) : coordinate i < 8 := by
  have h : coordinateQ i < 8 := by fin_cases i <;> decide +kernel
  simpa only [coordinate, Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).mpr h

theorem coordinate_mono : StrictMono coordinate := by
  intro i j h
  exact (Rat.cast_lt (K:=ℝ)).mpr (coordinateQ_mono h)

private def lower0 (i : Fin 4) : ℚ := ![602/1000, 542/1000, 508/1000, 484/1000] i

private def lower1 (i : Fin 4) : ℚ := ![790/1000, 723/1000, 683/1000, 655/1000] i

private def partialQ (j : ℕ) (i : Fin 4) : ℚ :=
  ∑ n ∈ range 32, termQ j (coordinateQ i) n

private theorem rational_error (j : Fin 2) (i : Fin 4) :
    2*|termQ j.val (coordinateQ i) 32| ≤ (1/10000:ℚ) := by
  fin_cases j <;> fin_cases i <;> decide +kernel

private theorem rational_main0 (i : Fin 4) :
    lower0 i+1/10000 < (-1:ℚ)^(i.val+1)*partialQ 0 i := by
  fin_cases i <;> decide +kernel

private theorem rational_main1 (i : Fin 4) :
    lower1 i+1/10000 < (-1:ℚ)^(i.val+1)*partialQ 1 i := by
  fin_cases i <;> decide +kernel

private theorem partial_cast (j : ℕ) (i : Fin 4) :
    (partialQ j i : ℝ) = ∑ n ∈ range 32, term j (coordinate i) n := by
  rw [partialQ, Rat.cast_sum]
  simp only [coordinate, term_cast]

private theorem sign_lower {j : Fin 2} {i : Fin 4} {l : ℚ}
    (h : l+1/10000 < (-1:ℚ)^(i.val+1)*partialQ j.val i) :
    (l:ℝ) < (-1:ℝ)^(i.val+1)*fundamental j.val (coordinate i) := by
  have hm : (l:ℝ)+1/10000 < (-1:ℝ)^(i.val+1)*(partialQ j.val i:ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_neg] using (Rat.cast_lt (K:=ℝ)).mpr h
  have ht : 2*|term j.val (coordinate i) 32| ≤ (1/10000:ℝ) := by
    rw [coordinate, ← term_cast]
    simpa only [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one] using
      (Rat.cast_le (K:=ℝ)).mpr (rational_error j i)
  have D := partial_error j.val (coordinate_pos i).le (coordinate_lt_eight i).le
  rw [← partial_cast] at D
  have absE : |(-1:ℝ)^(i.val+1)*(fundamental j.val (coordinate i)-(partialQ j.val i:ℝ))| ≤
      (1/10000:ℝ) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact D.trans ht
  have lo := (abs_le.mp absE).1
  rw [mul_sub] at lo
  linarith

/-- A common certified lower bound on the magnitude of any nonnegative
combination of the two fundamental solutions at the four coordinates. -/
theorem projection_lower {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p+q) (i : Fin 4) :
    (12/25:ℝ)*p+(13/20:ℝ)*q <
      (-1:ℝ)^(i.val+1)*
        (p*fundamental 0 (coordinate i)+q*fundamental 1 (coordinate i)) := by
  have h₀ := sign_lower (j := 0) (rational_main0 i)
  have h₁ := sign_lower (j := 1) (rational_main1 i)
  have b₀ : (12/25:ℝ) ≤ (lower0 i:ℝ) := by
    have H : (12/25:ℚ) ≤ lower0 i := by fin_cases i <;> decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr H
  have b₁ : (13/20:ℝ) ≤ (lower1 i:ℝ) := by
    have H : (13/20:ℚ) ≤ lower1 i := by fin_cases i <;> decide +kernel
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr H
  have a₀ : (12/25:ℝ) < (-1:ℝ)^(i.val+1)*fundamental 0 (coordinate i) := b₀.trans_lt h₀
  have a₁ : (13/20:ℝ) < (-1:ℝ)^(i.val+1)*fundamental 1 (coordinate i) := b₁.trans_lt h₁
  have eq : (-1:ℝ)^(i.val+1)*(p*fundamental 0 (coordinate i)+q*fundamental 1 (coordinate i)) =
      p*((-1:ℝ)^(i.val+1)*fundamental 0 (coordinate i))+
      q*((-1:ℝ)^(i.val+1)*fundamental 1 (coordinate i)) := by ring
  rw [eq, mul_comm (12/25:ℝ) p, mul_comm (13/20:ℝ) q]
  rcases lt_or_eq_of_le hp with hp' | hp'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a₀ hp') (mul_le_mul_of_nonneg_left a₁.le hq)
  · have hq' : 0 < q := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a₀.le hp) (mul_lt_mul_of_pos_left a₁ hq')

end GLZ.AirySeries
