module

public import GLZ.PositiveRay
public import GLZ.PositiveBrokenContour

/-! The two terms in the reflected moment rotate together to any
admissible Laplace scale. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory

noncomputable def scaledReflectionDensity (A B b : ℝ) (N : ℕ) (s : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  let C := complexReflectionPhase A B b z
  let S := (reflectionShift A b:ℂ)
  let w := -I*s
  (t:ℂ)^N*reflectionAmplitude A B b (s*(t:ℂ))*
    (Complex.exp (-(w*C)*(t:ℂ))-Complex.exp (-(w*(C+S))*(t:ℂ)))

theorem scaledReflectionDensity_differentiable (A B b : ℝ) (N : ℕ) (s : ℂ) (t : ℝ) :
    Differentiable ℂ (scaledReflectionDensity A B b N s t) := by
  unfold scaledReflectionDensity complexReflectionPhase
  fun_prop

theorem scale_I_exponent : (-I)*I = (1:ℂ) := by rw [neg_mul,← pow_two,I_sq,neg_neg]

theorem scale_tilt_exponent : (-I)*(1+I) = 1-I := by
  rw [mul_add,mul_one,scale_I_exponent]
  ring

theorem scaledReflectionDensity_I (A B b : ℝ) (N : ℕ) (q u : ℝ) :
    scaledReflectionDensity A B b N I q (u:ℂ) = reflectionDensity A B b N q u := by
  unfold scaledReflectionDensity reflectionDensity
  simp only [scale_I_exponent,one_mul,reflectionAmplitude_on_imaginary,
    complexReflectionPhase_ofReal]
  simp only [neg_mul,mul_comm ((q:ℂ)) _]

private theorem scaled_shift_growth {s : ℂ} {δ : ℝ} (hs : 0 ≤ (-I*s).re) (hδ : 0 ≤ δ) :
    0 ≤ ((-I*s)*(δ:ℂ)).re := by
  rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg hs hδ

theorem norm_scaledReflectionDensity_le {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {s z : ℂ} (hs : 0 ≤ s.re) (hs' : s ≠ 0) (hn : 0 ≤ (-I*s).re)
    {t R : ℝ} (ht : 0 < t) (hR : R ≤ ((-I*s)*complexReflectionPhase A B b z).re) :
    ‖scaledReflectionDensity A B b N s t z‖ ≤
      2*Real.exp (|Real.log A-Real.log B|/2)*(t^N*Real.exp (-R*t)) := by
  let C := complexReflectionPhase A B b z
  let δ := reflectionShift A b
  let w := -I*s
  have δ₀ : 0 ≤ δ := by unfold δ reflectionShift; positivity
  have E (a : ℂ) : ‖Complex.exp (-(w*a)*(t:ℂ))‖ = Real.exp (-(w*a).re*t) := by
    rw [norm_exp,neg_mul,neg_re]
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_mul]
  have hC : R ≤ (w*(C+(δ:ℂ))).re := by
    rw [mul_add,add_re]
    exact hR.trans (le_add_of_nonneg_right (scaled_shift_growth hn δ₀))
  have H : ‖Complex.exp (-(w*C)*(t:ℂ))-Complex.exp (-(w*(C+(δ:ℂ)))*(t:ℂ))‖ ≤
      2*Real.exp (-R*t) := by
    apply (norm_sub_le _ _).trans
    rw [E,E]
    have L := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hR) ht.le)
    have U := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hC) ht.le)
    linarith only [L,U]
  have p : 0 ≤ (s*(t:ℂ)).re := by
    rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg hs ht.le
  have m := norm_reflectionAmplitude_le hA hB hb p (mul_ne_zero hs' (ofReal_ne_zero.mpr ht.ne'))
  unfold scaledReflectionDensity
  change ‖(t:ℂ)^N*reflectionAmplitude A B b (s*(t:ℂ))*
    (Complex.exp (-(w*C)*(t:ℂ))-Complex.exp (-(w*(C+(δ:ℂ)))*(t:ℂ)))‖ ≤ _
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left m (pow_nonneg ht.le _)) H (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- The scaled density represents the difference of two holomorphic
Laplace integrals with the same weight and exponent of the scale. -/
theorem scaledReflection_integral {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {s z : ℂ} (hs : 0 ≤ s.re) (hn : 0 ≤ (-I*s).re)
    (hR : 0 < ((-I*s)*complexReflectionPhase A B b z).re) :
    let C := complexReflectionPhase A B b z
    let S := (reflectionShift A b:ℂ)
    let f := reflectionAmplitude A B b
    s^(N+1)*(∫ t in Ioi (0:ℝ), scaledReflectionDensity A B b N s t z) =
      rotatedLaplace f N (-I*C) s-rotatedLaplace f N (-I*(C+S)) s := by
  let C := complexReflectionPhase A B b z
  let δ := reflectionShift A b
  let f := reflectionAmplitude A B b
  have δ₀ : 0 ≤ δ := by unfold δ reflectionShift; positivity
  have ns : s ≠ 0 := by
    intro e
    simp [e] at hR
  have E (w : ℂ) : (-I*w)*s = (-I*s)*w := by ring
  have R : 0 < ((-I*s)*(C+(δ:ℂ))).re := by
    rw [mul_add,add_re]
    exact add_pos_of_pos_of_nonneg hR (scaled_shift_growth hn δ₀)
  have i (w : ℂ) (hw : 0 < ((-I*s)*w).re) :
      IntegrableOn (rotatedIntegrand f N (-I*w) s) (Ioi 0) :=
    rotatedIntegrand_integrable (reflectionAmplitude_differentiableAt hA hB hb)
      (norm_reflectionAmplitude_le hA hB hb) N hs ns (by rwa [E])
  have K (t : ℝ) : scaledReflectionDensity A B b N s t z =
      rotatedIntegrand f N (-I*C) s t-rotatedIntegrand f N (-I*(C+(δ:ℂ))) s t := by
    unfold scaledReflectionDensity rotatedIntegrand
    change (t:ℂ)^N*f (s*(t:ℂ))*_ = _
    rw [E C,E (C+(δ:ℂ))]
    ring
  dsimp only
  change _ = rotatedLaplace f N (-I*C) s - rotatedLaplace f N (-I*(C+(δ:ℂ))) s
  simp_rw [K]
  rw [integral_sub (i C hR) (i (C+(δ:ℂ)) R),rotatedLaplace,rotatedLaplace,mul_sub]

theorem scaledReflection_change {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {s s₀ z : ℂ} (hs : 0 ≤ s.re) (hn : 0 ≤ (-I*s).re)
    (hs₀ : 0 < s₀.re) (hn₀ : 0 ≤ (-I*s₀).re)
    (hR : 0 < ((-I*s)*complexReflectionPhase A B b z).re)
    (hR₀ : 0 < ((-I*s₀)*complexReflectionPhase A B b z).re) :
    s^(N+1)*(∫ t in Ioi (0:ℝ), scaledReflectionDensity A B b N s t z) =
      s₀^(N+1)*(∫ t in Ioi (0:ℝ), scaledReflectionDensity A B b N s₀ t z) := by
  let δ := reflectionShift A b
  have δ₀ : 0 ≤ δ := by unfold δ reflectionShift; positivity
  have E (w j : ℂ) : (-I*w)*j = (-I*j)*w := by ring
  have Hr {j : ℂ} (hj : 0 ≤ (-I*j).re) (hh : 0 < ((-I*j)*complexReflectionPhase A B b z).re) :
      0 < ((-I*j)*(complexReflectionPhase A B b z+(δ:ℂ))).re := by
    rw [mul_add,add_re]
    exact add_pos_of_pos_of_nonneg hh (scaled_shift_growth hj δ₀)
  rw [scaledReflection_integral hA hB hb N hs hn hR,scaledReflection_integral hA hB hb N hs₀.le hn₀ hR₀]
  congr 1
  · exact rotatedLaplace_eq_from (reflectionAmplitude_differentiableAt hA hB hb)
      (norm_reflectionAmplitude_le hA hB hb) N hs₀ (by rwa [E]) hs (by rwa [E])
  · exact rotatedLaplace_eq_from (reflectionAmplitude_differentiableAt hA hB hb)
      (norm_reflectionAmplitude_le hA hB hb) N hs₀ (by rw [E]; exact Hr hn₀ hR₀)
      hs (by rw [E]; exact Hr hn hR)

end GLZ.PositivePhase
