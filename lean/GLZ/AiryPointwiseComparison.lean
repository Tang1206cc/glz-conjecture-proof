module

public import GLZ.SchlafliAiryContour
public import GLZ.AiryRayDeformation
public import GLZ.AiryContourError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Pointwise comparison of the two kernels on the common finite
contour. The remainder retains the Gaussian decay of the slant. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def turningCubicKernel (ν t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t:ℂ)*cubicContourAction (2*(1-ν)) z)

private theorem norm_turning_kernels_sub {ν t M : ℝ} {z : ℂ}
    (ht : 0 ≤ t) (hA : ((t:ℂ)*schlafliAction ν z).re ≤ M)
    (hB : ((t:ℂ)*cubicContourAction (2*(1-ν)) z).re ≤ M) :
    ‖schlafliKernel ν t z-turningCubicKernel ν t z‖ ≤
      Real.exp M*(t*‖z‖^5*Real.cosh ‖z‖/60) := by
  have e : schlafliAction ν z-cubicContourAction (2*(1-ν)) z =
      2*Complex.sinh z-2*z-z^3/3 := by
    unfold schlafliAction cubicContourAction
    push_cast
    ring
  unfold schlafliKernel turningCubicKernel
  refine (norm_exp_sub_exp_le hA hB).trans ?_
  rw [← mul_sub,e,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (sinh_cubic_remainder z) ht).trans_eq (by ring)

theorem norm_turning_kernels_vertical {ν t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    ‖schlafliKernel ν t ((δ:ℂ)*I)-turningCubicKernel ν t ((δ:ℂ)*I)‖ ≤
      t*δ^5*Real.cosh δ/60 := by
  have s : (schlafliAction ν ((δ:ℂ)*I)).re = 0 := by
    simpa only [ofReal_zero,zero_add,Real.sinh_zero,zero_mul,mul_zero,sub_zero]
      using schlafliAction_re ν 0 δ
  have c : (cubicContourAction (2*(1-ν)) ((δ:ℂ)*I)).re = 0 := by
    simpa only [cubicContourAction,ofReal_zero,zero_add,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,sub_zero] using cubic_slant_real (2*(1-ν)) δ 0
  have S : ((t:ℂ)*schlafliAction ν ((δ:ℂ)*I)).re ≤ 0 := by
    rw [mul_re,ofReal_re,ofReal_im,s,mul_zero,zero_mul,sub_zero]
  have C : ((t:ℂ)*cubicContourAction (2*(1-ν)) ((δ:ℂ)*I)).re ≤ 0 := by
    rw [mul_re,ofReal_re,ofReal_im,c,mul_zero,zero_mul,sub_zero]
  simpa only [Real.exp_zero,one_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg hδ]
    using norm_turning_kernels_sub ht S C

theorem norm_turning_kernels_slant {A B b β t v : ℝ}
    (hν : reflectionNu A B b = Real.cos β)
    (ht : 0 ≤ t) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hδ : β+v ≤ Real.pi/2) :
    let ν := reflectionNu A B b
    let z := (v:ℂ)+((β+v:ℝ):ℂ)*I
    let M := -t*(ν*v^3/3+(4/Real.pi)*Real.sin β*v^2)
    ‖schlafliKernel ν t z-turningCubicKernel ν t z‖ ≤
      Real.exp M*(t*‖z‖^5*Real.cosh ‖z‖/60) := by
  let ν := reflectionNu A B b
  let z := (v:ℂ)+((β+v:ℝ):ℂ)*I
  let P := ν*v^3/3+(4/Real.pi)*Real.sin β*v^2
  have s : (schlafliAction ν z).re ≤ -P := by
    have Q := shifted_slant_damping hβ hv hδ hν
    unfold shiftedPoint at Q
    rw [(reflectionPhase_parts A B b v (β+v)).2] at Q
    change (schlafliAction ν ((v:ℂ)+((β+v:ℝ):ℂ)*I)).re ≤ -P
    rw [schlafliAction_re]
    unfold P ν
    linarith only [Q]
  have c : (cubicContourAction (2*(1-ν)) z).re ≤ -P := by
    have cν : ν ≤ 1 := by rw [show ν = Real.cos β from hν]; exact Real.cos_le_one β
    have hμ : 2*(1-ν) ≤ β^2 := by
      change reflectionNu A B b = Real.cos β at hν
      have e := Real.one_sub_sq_div_two_le_cos (x := β)
      linarith only [e,show ν = Real.cos β from hν]
    have L : (4/Real.pi)*Real.sin β ≤ 2*β := by
      have P : (4/Real.pi:ℝ) ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      exact ((mul_le_mul_of_nonneg_left (Real.sin_le hβ) (by positivity : 0 ≤ 4/Real.pi)).trans
        (mul_le_mul_of_nonneg_right P hβ))
    have V := mul_le_mul_of_nonneg_right L (sq_nonneg v)
    have W := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ) hv
    have U := mul_le_mul_of_nonneg_right cν (pow_nonneg hv 3)
    change (cubicContourAction (2*(1-ν)) ((v:ℂ)+((β+v:ℝ):ℂ)*I)).re ≤ -P
    unfold cubicContourAction P
    rw [cubic_slant_real]
    linarith only [V,W,U,pow_nonneg hv 3]
  apply norm_turning_kernels_sub ht
  · simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left s ht).trans_eq (by ring)
  · simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left c ht).trans_eq (by ring)

end GLZ.PositivePhase
