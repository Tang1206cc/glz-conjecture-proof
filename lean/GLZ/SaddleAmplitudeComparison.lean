module

public import GLZ.SaddleAmplitude
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Comparing the Gamma amplitudes on the two separately rotated
rays loses at most one power of their rate ratio. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set GLZ.Binet

private theorem angularScaleLog_different_rays {a b q δ ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) (hε : ε ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ‖angularScaleLog a b δ q-angularScaleLog a b ε q‖ ≤ Real.pi := by
  let X := moment 0 ((a*q:ℝ):ℂ)-moment 0 ((b*q:ℝ):ℂ)
  have ea (d : ℝ) (hd : d ∈ Ioo (0:ℝ) (Real.pi/2)) :
      ‖angularScaleLog a b d q-X‖ ≤ d := by
    unfold angularScaleLog X
    rw [sub_sub_sub_comm]
    have A := norm_moment_angular_sub_le (mul_pos ha hq) (Ioo_subset_Icc_self hd) hd.2
    have B := norm_moment_angular_sub_le (mul_pos hb hq) (Ioo_subset_Icc_self hd) hd.2
    exact (norm_sub_le _ _).trans (by linarith only [A,B])
  calc
    _ = ‖(angularScaleLog a b δ q-X)-(angularScaleLog a b ε q-X)‖ := by
      rw [sub_sub_sub_cancel_right]
    _ ≤ ‖angularScaleLog a b δ q-X‖+‖angularScaleLog a b ε q-X‖ := norm_sub_le _ _
    _ ≤ Real.pi := by linarith only [ea δ hδ, ea ε hε,hδ.2,hε.2]

theorem norm_scaleStirling_reflected_relative {a b q u δ ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hu : 1 ≤ u)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) (hε : ε ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ‖scaleStirling a b (angularBinetPoint (q/u) ε)‖ ≤
      100*u*‖scaleStirling a b (angularBinetPoint q δ)‖ := by
  have up : 0 < u := zero_lt_one.trans_le hu
  have r := div_pos hq up
  let X := angularScaleLog a b ε (q/u)
  let Y := angularScaleLog a b ε q
  let Z := angularScaleLog a b δ q
  have A : ‖X-Y‖ ≤ Real.log u := by
    have h := angularScaleLog_logRadius_lipschitz ha hb hε (Real.log (q/u)) (Real.log q)
    rw [Real.exp_log r,Real.exp_log hq,Real.log_div hq.ne' up.ne',
      show Real.log q-Real.log u-Real.log q = -Real.log u by ring,
      abs_neg,abs_of_nonneg (Real.log_nonneg hu)] at h
    exact h
  have B : ‖Y-Z‖ ≤ Real.pi := angularScaleLog_different_rays ha hb hq hε hδ
  have L : X.re ≤ Z.re+Real.log u+Real.pi := by
    have a₁ := (abs_re_le_norm (X-Y)).trans A
    have a₂ := (abs_re_le_norm (Y-Z)).trans B
    rw [sub_re] at a₁ a₂
    linarith only [(abs_le.mp a₁).2,(abs_le.mp a₂).2]
  have e : Real.exp Real.pi ≤ 100 := calc
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr Real.pi_lt_four.le
    _ = (Real.exp 1)^4 := by rw [show (4:ℝ) = ((4:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num
  rw [scaleStirling_angular_eq ha hb r hε,scaleStirling_angular_eq ha hb hq hδ,
    norm_exp,norm_exp]
  change Real.exp X.re ≤ 100*u*Real.exp Z.re
  calc
    _ ≤ Real.exp (Z.re+Real.log u+Real.pi) := Real.exp_le_exp.mpr L
    _ = Real.exp Real.pi*u*Real.exp Z.re := by rw [Real.exp_add,Real.exp_add,Real.exp_log up]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e up.le) (Real.exp_pos _).le

end GLZ.PositivePhase
