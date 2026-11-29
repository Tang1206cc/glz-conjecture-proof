module

public import GLZ.PositiveKernel
public import GLZ.PositiveAiryPath
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Schläfli kernel uses the short slant on the turning-point contour.
The left half-line contributes only a real term, and the horizontal tail
has an exact exponential majorant. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory

noncomputable def schlafliKernel (ν t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((t:ℂ)*schlafliAction ν z)

theorem schlafliAction_re (ν v δ : ℝ) :
    (schlafliAction ν ((v:ℂ)+(δ:ℂ)*I)).re = 2*(Real.sinh v*Real.cos δ-ν*v) := by
  unfold schlafliAction
  rw [Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,
    ← ofReal_sinh,← ofReal_cosh,← ofReal_sin,← ofReal_cos]
  simp only [mul_re,mul_im,add_re,add_im,sub_re,ofReal_re,ofReal_im,I_re,I_im,
    zero_mul,mul_zero,mul_one,sub_zero,zero_add,add_zero]
  norm_num

private theorem horizontal_kernel_norm (ν t v : ℝ) :
    ‖schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)‖ = Real.exp (-(2*t*ν)*v) := by
  rw [schlafliKernel,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    schlafliAction_re,Real.cos_pi_div_two,mul_zero,zero_sub]
  congr 1
  ring

private theorem horizontal_kernel_integrable {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (L : ℝ) :
    IntegrableOn (fun v : ℝ => schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)) (Ioi L) := by
  have c : Continuous (fun v : ℝ => schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)) := by
    unfold schlafliKernel schlafliAction
    fun_prop
  have p : 0 < 2*t*ν := by positivity
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos p) L).mono' c.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun v => (horizontal_kernel_norm ν t v).le

theorem norm_schlafli_horizontal_tail_le {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (L : ℝ) :
    ‖∫ v in Ioi L, schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)‖ ≤
      Real.exp (-(2*t*ν)*L)/(2*t*ν) := by
  have p : 0 < 2*t*ν := by positivity
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [horizontal_kernel_norm]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos p)]
  ring

private theorem schlafli_left_im_zero (ν t : ℝ) :
    (∫ v in Iic (0:ℝ), schlafliKernel ν t (v:ℂ)).im = 0 := by
  have E (v : ℝ) :
      schlafliKernel ν t (v:ℂ) = ((Real.exp (t*(2*(Real.sinh v-ν*v))):ℝ):ℂ) := by
    unfold schlafliKernel schlafliAction
    push_cast
    rw [← ofReal_sinh]
  simp only [E,integral_complex_ofReal,ofReal_im]

theorem schlafliContour_im_eq_slant {ν t β : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (hβ : β ≤ Real.pi/2) :
    let L := Real.pi/2-β
    (schlafliContour ν t).im =
      ((∫ δ in (0:ℝ)..β, schlafliKernel ν t ((δ:ℂ)*I))*I+
        (∫ v in (0:ℝ)..L, schlafliKernel ν t ((v:ℂ)+((β+v:ℝ):ℂ)*I))*(1+I)+
        (∫ v in Ioi L, schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I))).im := by
  let L := Real.pi/2-β
  let f (v : ℝ) := schlafliKernel ν t ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)
  let k := schlafliKernel ν t
  let F (z : ℂ) := k (z+((Real.pi/2:ℝ):ℂ)*I)
  have adj (v δ : ℝ) : F (shiftedPoint v δ) = k ((v:ℂ)+(δ:ℂ)*I) := by
    unfold F shiftedPoint
    rw [sub_add_cancel]
  have A : Differentiable ℂ F := by
    unfold F k schlafliKernel schlafliAction
    fun_prop
  have e := upperContour_eq_slant A β
  simp only [adj,ofReal_zero,zero_add] at e
  have i : IntegrableOn f (Ioi 0) := horizontal_kernel_integrable hν ht 0
  have j : IntegrableOn f (Ioi L) := i.mono_set (Ioi_subset_Ioi (sub_nonneg.mpr hβ))
  have split : (∫ v in Ioi (0:ℝ), f v) = (∫ v in (0:ℝ)..L, f v)+(∫ v in Ioi L, f v) :=
    (intervalIntegral.integral_interval_add_Ioi i j).symm
  change ((∫ v in Iic (0:ℝ), schlafliKernel ν t (v:ℂ))+
    (∫ δ in Icc (0:ℝ) (Real.pi/2), k ((δ:ℂ)*I))*I+
    (∫ v in Ioi (0:ℝ), f v)).im = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    split,← add_assoc,add_assoc _ _ (∫ v in (0:ℝ)..L, f v)]
  have eq :
      (∫ δ in (0:ℝ)..(Real.pi/2), k ((δ:ℂ)*I))*I+(∫ v in (0:ℝ)..L, f v) =
      (∫ δ in (0:ℝ)..β, k ((δ:ℂ)*I))*I+
        (∫ v in (0:ℝ)..L, k ((v:ℂ)+((β+v:ℝ):ℂ)*I))*(1+I) := e
  rw [eq]
  simp only [add_im,schlafli_left_im_zero,zero_add,k,L,f]

end GLZ.PositivePhase
