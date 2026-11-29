module

public import GLZ.PositiveContour
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A fixed left shift and its vertical connector give a contour with
positive imaginary action throughout the oscillatory parameter range. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def shiftedPoint (v δ : ℝ) : ℂ :=
  (v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I

theorem shiftedPoint_real (v : ℝ) : shiftedPoint v (Real.pi/2) = (v:ℂ) := by
  unfold shiftedPoint
  ring

theorem shiftedPoint_left (v : ℝ) :
    shiftedPoint v 0 = (v:ℂ)+((-(Real.pi/2):ℝ):ℂ)*I := by
  simp [shiftedPoint,sub_eq_add_neg]

private theorem abs_le_neg_sinh {v : ℝ} (hv : v ≤ 0) : |v| ≤ -Real.sinh v := by
  have h := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hv)
  simpa only [Real.sinh_neg,abs_of_nonpos hv] using h

theorem shifted_left_im_lower {A B b v : ℝ} (hv : v ≤ 0) :
    reflectionClock A B b+2*(1-reflectionNu A B b)*|v| ≤
      (complexReflectionPhase A B b (shiftedPoint v 0)).im := by
  unfold shiftedPoint
  rw [(reflectionPhase_parts A B b v 0).2,Real.cos_zero,mul_one,abs_of_nonpos hv]
  have H := abs_le_neg_sinh hv
  rw [abs_of_nonpos hv] at H
  nlinarith only [H]

theorem shifted_bridge_im (A B b δ : ℝ) :
    (complexReflectionPhase A B b (shiftedPoint 0 δ)).im = reflectionClock A B b := by
  unfold shiftedPoint
  rw [(reflectionPhase_parts A B b 0 δ).2]
  simp

theorem shifted_right_im (A B b v : ℝ) :
    (complexReflectionPhase A B b (v:ℂ)).im = reflectionClock A B b+2*reflectionNu A B b*v := by
  rw [complexReflectionPhase_ofReal]
  simp [reflectionPhase]

theorem exterior_real_ge_cosh {A B b : ℝ} (hν : reflectionNu A B b < 1/4) (v : ℝ) :
    Real.cosh v ≤ (complexReflectionPhase A B b (v:ℂ)).re := by
  have B : Real.pi*reflectionNu A B b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hν.le Real.pi_pos.le
    linarith only [h,Real.pi_lt_four]
  rw [complexReflectionPhase_ofReal]
  simp only [reflectionPhase,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,sub_zero]
  linarith only [B,Real.one_le_cosh v]

theorem tilt_real (z : ℂ) : ((1-I)*z).re = z.re+z.im := by
  simp [mul_re,sub_re,sub_im]

private theorem sin_add_cos_ge_one {δ : ℝ} (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) :
    1 ≤ Real.sin δ+Real.cos δ := by
  have s : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 (hδ.2.trans (half_le_self Real.pi_pos.le))
  have c := Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hδ.1,hδ.2⟩
  by_contra! h
  have H := pow_lt_pow_left₀ h (add_nonneg s c) (by decide : (2:ℕ) ≠ 0)
  nlinarith only [H,Real.sin_sq_add_cos_sq δ,mul_nonneg s c]

/-- Near the exterior end the tilted action grows uniformly along each
left vertical connector, including the one over the origin. -/
theorem exterior_tilt_left_lower {A B b v δ : ℝ}
    (hν : reflectionNu A B b < 1/4) (hv : v ≤ 0) (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) :
    reflectionClock A B b+|v|/2 ≤
      ((1-I)*complexReflectionPhase A B b (shiftedPoint v δ)).re := by
  let ν := reflectionNu A B b
  have s : δ/2 ≤ Real.sin δ := by
    have h : (1/2:ℝ) ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    have e := (mul_le_mul_of_nonneg_right h hδ.1).trans (Real.mul_le_sin hδ.1 hδ.2)
    linarith only [e]
  have sn : 0 ≤ Real.sin δ := (div_nonneg hδ.1 (by norm_num)).trans s
  have c := Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans hδ.1,hδ.2⟩
  have H : -Real.sinh v ≤ Real.cosh v := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith only [Real.exp_pos v]
  have absS := abs_le_neg_sinh hv
  have J : 2*ν*δ ≤ Real.cosh v*Real.sin δ := by
    have e := mul_le_mul_of_nonneg_right (show 2*ν ≤ 1/2 by dsimp [ν]; linarith) hδ.1
    nlinarith only [e,s,le_mul_of_one_le_left sn (Real.one_le_cosh v)]
  have V : -Real.sinh v ≤ Real.cosh v*Real.sin δ+2*(-Real.sinh v)*Real.cos δ := by
    have p : 0 ≤ -Real.sinh v := (abs_nonneg v).trans absS
    have e := mul_le_mul_of_nonneg_left (sin_add_cos_ge_one hδ) p
    have t := mul_le_mul_of_nonneg_right H sn
    nlinarith only [e,t,mul_nonneg p c]
  have R : |v|/2 ≤ -Real.sinh v+2*ν*v := by
    have T := mul_le_mul_of_nonpos_right (show 2*ν ≤ 1/2 by dsimp [ν]; linarith) hv
    rw [abs_of_nonpos hv] at absS ⊢
    linarith only [T,absS]
  unfold shiftedPoint
  rw [tilt_real,(reflectionPhase_parts A B b v δ).1,(reflectionPhase_parts A B b v δ).2]
  change _ ≤ 2*Real.cosh v*Real.sin δ-2*ν*δ+
    (reflectionClock A B b+2*ν*v-2*Real.sinh v*Real.cos δ)
  linarith only [J,V,R]

theorem exterior_tilt_right_lower {A B b v : ℝ}
    (hp : 0 ≤ reflectionNu A B b) (hν : reflectionNu A B b < 1/4) (hv : 0 ≤ v) :
    reflectionClock A B b+|v|/2 ≤ ((1-I)*complexReflectionPhase A B b (v:ℂ)).re := by
  have E : |v|/2 ≤ Real.cosh v := by
    rw [← Real.cosh_abs v,Real.cosh_eq]
    linarith [Real.add_one_le_exp |v|,Real.exp_pos (-|v|)]
  rw [tilt_real,shifted_right_im]
  linarith only [E,exterior_real_ge_cosh hν v,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hp) hv]

end GLZ.PositivePhase
