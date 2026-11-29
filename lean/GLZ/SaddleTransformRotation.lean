module

public import GLZ.PositiveRay
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Rotate either reflected Laplace integral to a unit-rate radial
Gamma integral. A common rotation keeps the reflection factor intact. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory

noncomputable def reflectionScaleDensity (A B b : ℝ) (N : ℕ) (C z : ℂ) (q : ℝ) : ℂ :=
  (q:ℂ)^N*Complex.exp ((I*C*z)*(q:ℂ))*reflectionAmplitude A B b (z*(q:ℂ))

theorem reflectionScaleDensity_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {C z : ℂ} (hz : 0 ≤ z.re) (hr : 0 < (-(I*C)*z).re) :
    IntegrableOn (reflectionScaleDensity A B b N C z) (Ioi 0) := by
  have zn : z ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_re] at hr
    exact (lt_irrefl 0 hr)
  have e := rotatedIntegrand_integrable (f := reflectionAmplitude A B b)
    (reflectionAmplitude_differentiableAt hA hB hb) (norm_reflectionAmplitude_le hA hB hb)
    N hz zn hr
  have eq : rotatedIntegrand (reflectionAmplitude A B b) N (-(I*C)) z =
      reflectionScaleDensity A B b N C z := by
    funext q
    simp only [rotatedIntegrand,reflectionScaleDensity,neg_mul,neg_neg]
  rwa [eq] at e

theorem reflectionRayIntegral_on_scale {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {C z : ℂ} (hC : 0 < C.im) (hz : 0 ≤ z.re) (hr : 0 < (-(I*C)*z).re) :
    reflectionRayIntegral A B b N C =
      z^(N+1)*(∫ q in Ioi (0:ℝ), reflectionScaleDensity A B b N C z q) := by
  have w : 0 < (-(I*C)).re := by simpa only [neg_re,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,neg_neg] using hC
  have e := rotatedLaplace_eq (f := reflectionAmplitude A B b)
    (reflectionAmplitude_differentiableAt hA hB hb) (norm_reflectionAmplitude_le hA hB hb) N w hz hr
  simpa only [reflectionRayIntegral,rotatedLaplace,rotatedIntegrand,reflectionScaleDensity,
    mul_one,one_mul,one_pow,neg_mul,neg_neg] using e.symm

noncomputable def saddleLaplaceScale (C : ℂ) : ℂ := I/C

theorem saddleLaplaceScale_main {C : ℂ} (hC : C ≠ 0) : -(I*C)*saddleLaplaceScale C = 1 := by
  unfold saddleLaplaceScale
  rw [show -(I*C)*(I/C) = -(I*I)*(C/C) by ring,← pow_two,I_sq,neg_neg,div_self hC,one_mul]

theorem saddleLaplaceScale_shift {C : ℂ} (hC : C ≠ 0) (Δ : ℝ) :
    -(I*(C+(Δ:ℂ)))*saddleLaplaceScale C = 1+(Δ:ℂ)/C := by
  have e := saddleLaplaceScale_main hC
  unfold saddleLaplaceScale at *
  rw [show -(I*(C+(Δ:ℂ)))*(I/C) = -(I*C)*(I/C)+(-(I*(Δ:ℂ)))*(I/C) by ring,e]
  rw [show -(I*(Δ:ℂ))*(I/C) = -(I*I)*((Δ:ℂ)/C) by ring,← pow_two,I_sq,neg_neg,one_mul]

theorem saddleLaplaceScale_re_pos {C : ℂ} (hi : 0 < C.im) : 0 < (saddleLaplaceScale C).re := by
  have hn : C ≠ 0 := by intro e; simp [e] at hi
  unfold saddleLaplaceScale
  rw [div_eq_mul_inv,mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,inv_im,neg_div,neg_neg]
  exact div_pos hi (normSq_pos.mpr hn)

theorem saddleLaplaceScale_arg {C : ℂ} (hC : C ≠ 0) :
    saddleLaplaceScale C = I*Complex.exp (-(C.arg:ℂ)*I)/(‖C‖:ℂ) := by
  have hn : (‖C‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC)
  unfold saddleLaplaceScale
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ hC
  calc
    _ = I*(‖C‖:ℂ) := by field_simp [hC] <;> ring
    _ = _ := by
      have e : Complex.exp ((C.arg:ℂ)*I)*Complex.exp (-(C.arg:ℂ)*I) = 1 := by
        rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
      conv_rhs => lhs; rw [← norm_mul_exp_arg_mul_I C]
      rw [show ((‖C‖:ℂ)*Complex.exp ((C.arg:ℂ)*I))*(I*Complex.exp (-(C.arg:ℂ)*I)) =
        I*(‖C‖:ℂ)*(Complex.exp ((C.arg:ℂ)*I)*Complex.exp (-(C.arg:ℂ)*I)) by ring,e,mul_one]

theorem reflectionRayIntegral_unit_rate {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {C : ℂ} (hi : 0 < C.im) :
    reflectionRayIntegral A B b N C = (saddleLaplaceScale C)^(N+1)*
      (∫ q in Ioi (0:ℝ), (q:ℂ)^N*Complex.exp (-(q:ℂ))*
        reflectionAmplitude A B b (saddleLaplaceScale C*(q:ℂ))) := by
  have hn : C ≠ 0 := by intro e; simp [e] at hi
  have eq : I*C*saddleLaplaceScale C = -1 := by
    have e := saddleLaplaceScale_main hn
    simpa only [neg_mul,neg_eq_iff_eq_neg] using e
  rw [reflectionRayIntegral_on_scale hA hB hb N hi (saddleLaplaceScale_re_pos hi).le
    (by rw [saddleLaplaceScale_main hn]; simp)]
  simp only [reflectionScaleDensity,eq,neg_one_mul]

theorem reflectionRayDifference_unit_rate {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {C : ℂ} (hi : 0 < C.im) (hr : 0 ≤ C.re) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    reflectionRayIntegral A B b N C-reflectionRayIntegral A B b N (C+(Δ:ℂ)) =
      (saddleLaplaceScale C)^(N+1)*
        (∫ q in Ioi (0:ℝ), (q:ℂ)^N*Complex.exp (-(q:ℂ))*
          reflectionAmplitude A B b (saddleLaplaceScale C*(q:ℂ))*
            (1-Complex.exp (-((Δ:ℂ)/C)*(q:ℂ)))) := by
  let z := saddleLaplaceScale C
  have hn : C ≠ 0 := by intro e; simp [e] at hi
  have hzi : 0 ≤ z.re := (saddleLaplaceScale_re_pos hi).le
  have hci : 0 < (C+(Δ:ℂ)).im := by simpa only [add_im,ofReal_im,add_zero] using hi
  have r₀ : 0 < (-(I*C)*z).re := by rw [show -(I*C)*z = 1 from saddleLaplaceScale_main hn]; simp
  have r₁ : 0 < (-(I*(C+(Δ:ℂ)))*z).re := by
    rw [show -(I*(C+(Δ:ℂ)))*z = 1+(Δ:ℂ)/C from saddleLaplaceScale_shift hn Δ,
      add_re,one_re,div_eq_mul_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hΔ (div_nonneg hr (normSq_nonneg C)))
  rw [reflectionRayIntegral_on_scale hA hB hb N hi hzi r₀,
    reflectionRayIntegral_on_scale hA hB hb N hci hzi r₁,← mul_sub,
    ← integral_sub (reflectionScaleDensity_integrable hA hB hb N hzi r₀)
      (reflectionScaleDensity_integrable hA hB hb N hzi r₁)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro q _
  have e₀ : I*C*z = -1 := by
    simpa only [neg_mul,neg_eq_iff_eq_neg] using saddleLaplaceScale_main hn
  have e₁ : I*(C+(Δ:ℂ))*z = -1-(Δ:ℂ)/C := by
    simpa only [neg_mul,neg_eq_iff_eq_neg,neg_add,sub_eq_add_neg] using saddleLaplaceScale_shift hn Δ
  change reflectionScaleDensity A B b N C z q-reflectionScaleDensity A B b N (C+(Δ:ℂ)) z q =
    _*reflectionAmplitude A B b (z*(q:ℂ))*_
  unfold reflectionScaleDensity
  rw [e₀,e₁,show (-1-(Δ:ℂ)/C)*(q:ℂ) = -(q:ℂ)+(-((Δ:ℂ)/C))*(q:ℂ) by ring,
    neg_one_mul,Complex.exp_add]
  ring

end GLZ.PositivePhase
