module

public import GLZ.AiryPointwiseComparison

/-! Exact scaling of the cubic approximation to the Airy integral,
including both pieces of its deformed contour. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory

noncomputable def turningCubicIntegral (ν t β : ℝ) : ℂ :=
  (∫ y in (0:ℝ)..β, turningCubicKernel ν t ((y:ℂ)*I))*I+
    (∫ r in Ioi (0:ℝ), turningCubicKernel ν t ((r:ℂ)+((β+r:ℝ):ℂ)*I))*(1+I)

private theorem turningCubicKernel_scale {ν t γ : ℝ} (hc : t*γ^3 = 1) (z : ℂ) :
    turningCubicKernel ν t ((γ:ℂ)*z) =
      cubicContourKernel (2*t*(1-ν)*γ) z := by
  have h : (t:ℂ)*(γ:ℂ)^3 = 1 := by exact_mod_cast hc
  unfold turningCubicKernel cubicContourKernel cubicContourAction
  congr 1
  push_cast
  calc
    _ = ((t:ℂ)*(γ:ℂ)^3)*z^3/3+(2*(t:ℂ)*(1-(ν:ℂ))*(γ:ℂ))*z := by ring
    _ = _ := by rw [h,one_mul]

theorem turningCubicIntegral_scale {ν t γ β : ℝ} (hg : 0 < γ) (hc : t*γ^3 = 1) :
    turningCubicIntegral ν t β =
      (γ:ℂ)*cubicSlantIntegral (2*t*(1-ν)*γ) (β/γ) := by
  let m := 2*t*(1-ν)*γ
  let w := β/γ
  let f (y : ℝ) := turningCubicKernel ν t ((y:ℂ)*I)
  let h (r : ℝ) := turningCubicKernel ν t ((r:ℂ)+((β+r:ℝ):ℂ)*I)
  let F (y : ℝ) := cubicContourKernel m ((y:ℂ)*I)
  let H (r : ℝ) := cubicContourKernel m ((r:ℂ)+((w+r:ℝ):ℂ)*I)
  have R : γ*w = β := by
    unfold w
    field_simp [hg.ne']
  have V (y : ℝ) : f (γ*y) = F y := by
    unfold f F
    rw [ofReal_mul,mul_assoc,turningCubicKernel_scale hc]
  have S (r : ℝ) : h (γ*r) = H r := by
    have e : ((γ*r:ℝ):ℂ)+((β+γ*r:ℝ):ℂ)*I =
        (γ:ℂ)*((r:ℂ)+((w+r:ℝ):ℂ)*I) := by
      have E : ((γ:ℂ)*(w:ℂ)) = (β:ℂ) := by exact_mod_cast R
      push_cast
      linear_combination -E*I
    unfold h H
    rw [e,turningCubicKernel_scale hc]
  have P := intervalIntegral.smul_integral_comp_mul_left (f := f) (a := 0) (b := w) γ
  have Q := integral_comp_mul_left_Ioi' h (0:ℝ) hg
  rw [mul_zero,R,Complex.real_smul] at P
  rw [mul_zero,Complex.real_smul] at Q
  simp only [V] at P
  simp only [S] at Q
  change ((∫ y in (0:ℝ)..β, f y)*I + (∫ r in Ioi (0:ℝ), h r)*(1+I)) =
    (γ:ℂ)*((∫ y in (0:ℝ)..w, F y)*I+(∫ r in Ioi (0:ℝ), H r)*(1+I))
  rw [← P,← Q]
  ring

theorem turningCubicIntegral_im {ν t γ β : ℝ} (hn : ν ≤ 1) (ht : 0 < t)
    (hg : 0 < γ) (hc : t*γ^3 = 1) (hβ : 0 ≤ β) :
    (turningCubicIntegral ν t β).im = γ*GLZ.AirySeries.rayValue (2*t*(1-ν)*γ) := by
  rw [turningCubicIntegral_scale hg hc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  rw [airyValue_eq_cubicSlant (by positivity : 0 ≤ 2*t*(1-ν)*γ) (div_nonneg hβ hg.le)]

end GLZ.PositivePhase
