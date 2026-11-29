module

public import GLZ.SaddleActionBounds
public import GLZ.RationalExpHorner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Uniform hyperbolic Taylor bounds for the normalized saddle coordinate.
The cotangent factor offsets the quadratic contribution as the saddle
moves farther from the turning point. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set GLZ.RationalIntervals

private theorem exp_eight_fifths_upper : Real.exp (8/5) ≤ 4954/1000 := by
  have B := (expHornerBound_contains (q := 8/5) (by decide +kernel)).2
  have U : (expHornerBound (8/5)).upper ≤ (4954/1000:ℚ) := by decide +kernel
  push_cast at B
  exact B.trans (by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr U)

private theorem exp_neg_eight_fifths_interval :
    201/1000 ≤ Real.exp (-(8/5)) ∧ Real.exp (-(8/5)) ≤ 203/1000 := by
  have B := expHornerBound_contains (q := -(8/5)) (by decide +kernel)
  have L : (201/1000:ℚ) ≤ (expHornerBound (-(8/5))).lower := by decide +kernel
  have U : (expHornerBound (-(8/5))).upper ≤ (203/1000:ℚ) := by decide +kernel
  obtain ⟨l,u⟩ := B
  push_cast at l u
  have L' : (201/1000:ℝ) ≤ ((expHornerBound (-(8/5))).lower:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr L
  have U' : ((expHornerBound (-(8/5))).upper:ℝ) ≤ 203/1000 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr U
  exact ⟨L'.trans l,u.trans U'⟩

private theorem real_cosh_eight_fifths : Real.cosh (8/5) ≤ 13/5 := by
  rw [Real.cosh_eq]
  linarith only [exp_eight_fifths_upper,exp_neg_eight_fifths_interval.2]

private theorem real_sinh_eight_fifths : Real.sinh (8/5) ≤ 12/5 := by
  rw [Real.sinh_eq]
  linarith only [exp_eight_fifths_upper,exp_neg_eight_fifths_interval.1]

private theorem norm_series_tail_le {p : ℕ → ℕ} {d : ℕ} {R : ℝ} (hp : ∀ n, d ≤ p n)
    {z : ℂ} (hR : 0 < R) (hz : ‖z‖ ≤ R)
    (h : Summable (fun n : ℕ => R^(p n)/(p n).factorial)) :
    ‖∑' n : ℕ, z^(p n)/((p n).factorial:ℂ)‖ ≤
      (‖z‖^d/R^d)*(∑' n : ℕ, R^(p n)/((p n).factorial:ℝ)) := by
  let a (n : ℕ) := z^(p n)/((p n).factorial:ℂ)
  let b (n : ℕ) := (‖z‖^d/R^d)*(R^(p n)/((p n).factorial:ℝ))
  have B (n : ℕ) : ‖a n‖ ≤ b n := by
    have E : p n = d+(p n-d) := (Nat.add_sub_of_le (hp n)).symm
    have P : ‖z‖^(p n) ≤ (‖z‖^d/R^d)*R^(p n) := calc
      _ = ‖z‖^d*‖z‖^(p n-d) := by nth_rw 1 [E]; rw [pow_add]
      _ ≤ ‖z‖^d*R^(p n-d) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by
        nth_rw 2 [E]
        rw [pow_add]
        field_simp [(pow_pos hR d).ne'] <;> ring
    unfold a b
    rw [norm_div,norm_pow,norm_natCast,← mul_div_assoc]
    exact div_le_div_of_nonneg_right P (Nat.cast_nonneg _)
  have sb : Summable b := h.mul_left _
  have sa : Summable (fun n => ‖a n‖) :=
    sb.of_norm_bounded (fun n => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact B n)
  change ‖∑' n, a n‖ ≤ _
  refine (norm_tsum_le_tsum_norm sa).trans ((sa.tsum_le_tsum B sb).trans_eq ?_)
  exact tsum_mul_left

theorem norm_cosh_sub_one_saddle {z : ℂ} (hz : ‖z‖ ≤ 8/5) :
    ‖Complex.cosh z-1‖ ≤ (5/8)*‖z‖^2 := by
  let R : ℝ := 8/5
  let p (n : ℕ) := 2*(n+1)
  have s := (Complex.hasSum_cosh z).summable.tsum_eq_zero_add
  rw [(Complex.hasSum_cosh z).tsum_eq] at s
  norm_num at s
  have Z : (∑' n : ℕ, z^(p n)/((p n).factorial:ℂ)) = Complex.cosh z-1 := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact s.symm
  have s' := (Real.hasSum_cosh R).summable.tsum_eq_zero_add
  rw [(Real.hasSum_cosh R).tsum_eq] at s'
  norm_num at s'
  have X : (∑' n : ℕ, R^(p n)/((p n).factorial:ℝ)) = Real.cosh R-1 := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact s'.symm
  have T := norm_series_tail_le (p := p) (d := 2) (fun n => by unfold p; omega)
    (by unfold R; positivity) (show ‖z‖ ≤ R from hz)
    ((summable_nat_add_iff 1).2 (Real.hasSum_cosh R).summable)
  rw [Z,X] at T
  unfold R at T
  apply T.trans
  have q : Real.cosh (8/5)-1 ≤ 8/5 := by linarith only [real_cosh_eight_fifths]
  have h := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ‖z‖^2/(8/5:ℝ)^2)
  exact h.trans_eq (by ring)

theorem norm_sinh_sub_id_saddle {z : ℂ} (hz : ‖z‖ ≤ 8/5) :
    ‖Complex.sinh z-z‖ ≤ (1/5)*‖z‖^3 := by
  let R : ℝ := 8/5
  let p (n : ℕ) := 2*(n+1)+1
  have s := (Complex.hasSum_sinh z).summable.tsum_eq_zero_add
  rw [(Complex.hasSum_sinh z).tsum_eq] at s
  norm_num at s
  have Z : (∑' n : ℕ, z^(p n)/((p n).factorial:ℂ)) = Complex.sinh z-z := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact s.symm
  have s' := (Real.hasSum_sinh R).summable.tsum_eq_zero_add
  rw [(Real.hasSum_sinh R).tsum_eq] at s'
  norm_num at s'
  have X : (∑' n : ℕ, R^(p n)/((p n).factorial:ℝ)) = Real.sinh R-R := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact s'.symm
  have T := norm_series_tail_le (p := p) (d := 3) (fun n => by unfold p; omega)
    (by unfold R; positivity) (show ‖z‖ ≤ R from hz)
    ((summable_nat_add_iff 1).2 (Real.hasSum_sinh R).summable)
  rw [Z,X] at T
  unfold R at T
  apply T.trans
  have q : Real.sinh (8/5)-8/5 ≤ (1/5)*(8/5:ℝ)^3 := by linarith only [real_sinh_eight_fifths]
  have h := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ‖z‖^3/(8/5:ℝ)^3)
  exact h.trans_eq (by ring)

noncomputable def saddleCot (β : ℝ) : ℝ := β*Real.cos β/Real.sin β

theorem saddleCot_bounds {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    0 ≤ saddleCot β ∧ saddleCot β ≤ 1-β^2/3 := by
  have bp := hβ.1
  have sp : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi bp (by linarith only [hβ.2,Real.pi_pos])
  have c : 0 ≤ Real.cos β :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [bp,Real.pi_pos],hβ.2⟩).le
  let f (x : ℝ) := (1-x^2/3)*Real.sin x-x*Real.cos x
  have d (x : ℝ) : HasDerivAt f ((x/3)*(Real.sin x-x*Real.cos x)) x := by
    have a := (((hasDerivAt_id x).pow 2).div_const (3:ℝ)).const_sub 1
    have b := (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    have h := (a.mul (Real.hasDerivAt_sin x)).sub b
    change HasDerivAt f _ x at h
    convert h using 1
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,show (2-1:ℕ)=1 by decide,pow_one,mul_one]
    ring
  have C : Continuous f := (show Differentiable ℝ f from fun x => (d x).differentiableAt).continuous
  have M : MonotoneOn f (Icc 0 β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 β) C.continuousOn
      (fun x _ => (d x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(d x).deriv]
    have H := realPart_pos (show x ∈ Ioo (0:ℝ) (Real.pi/2) from ⟨hx.1,hx.2.trans hβ.2⟩)
    unfold realPart at H
    exact mul_nonneg (div_nonneg hx.1.le (by norm_num)) (by linarith only [H])
  have H := M (left_mem_Icc.mpr bp.le) (right_mem_Icc.mpr bp.le) bp.le
  have z : f 0 = 0 := by simp [f]
  rw [z] at H
  unfold f at H
  exact ⟨div_nonneg (mul_nonneg bp.le c) sp.le, (div_le_iff₀ sp).mpr (by linarith only [H])⟩

end GLZ.PositivePhase
