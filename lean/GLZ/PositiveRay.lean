module

public import GLZ.ExteriorReflectionIntegral
public import GLZ.LaplaceRotation

/-! The reflection terms rotate to the same real Gamma weight. The
quarter-turn is an identity of holomorphic Laplace scales. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex GLZ.Binet GLZ.ExteriorGamma MeasureTheory Set

noncomputable def reflectionAmplitude (A B b : ℝ) (z : ℂ) : ℂ :=
  scaleStirling A B ((b:ℂ)*z)

theorem reflectionAmplitude_differentiableAt {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {z : ℂ} (hz : 0 ≤ z.re) (hN : z ≠ 0) :
    DifferentiableAt ℂ (reflectionAmplitude A B b) z := by
  have hp : 0 ≤ ((b:ℂ)*z).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_nonneg hb.le hz
  have h := differentiableAt_scaleStirling hA hB hp (mul_ne_zero (ofReal_ne_zero.mpr hb.ne') hN)
  exact h.comp z (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => (b:ℂ)*u) z)

theorem norm_reflectionAmplitude_le {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {z : ℂ} (hz : 0 ≤ z.re) (hN : z ≠ 0) :
    ‖reflectionAmplitude A B b z‖ ≤ Real.exp (|Real.log A-Real.log B|/2) := by
  have hp : 0 ≤ ((b:ℂ)*z).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_nonneg hb.le hz
  exact norm_scaleStirling_le hA hB hp (mul_ne_zero (ofReal_ne_zero.mpr hb.ne') hN)

noncomputable def reflectionRayIntegral (A B b : ℝ) (n : ℕ) (C : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), (t:ℂ)^n*Complex.exp ((I*C)*(t:ℂ))*reflectionAmplitude A B b (t:ℂ)

theorem reflectionAmplitude_on_imaginary (A B b t : ℝ) :
    reflectionAmplitude A B b (I*(t:ℂ)) = scaleStirling A B (((b*t:ℝ):ℂ)*I) := by
  unfold reflectionAmplitude
  rw [ofReal_mul]
  congr 1
  ring

theorem reflectionRayIntegral_rotate {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (n : ℕ) {C : ℂ} (hR : 0 < C.re) (hI : 0 < C.im) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^n*Complex.exp (-C*(t:ℂ))*
      scaleStirling A B (((b*t:ℝ):ℂ)*I)) =
      (-I)^(n+1)*reflectionRayIntegral A B b n C := by
  have h := laplace_quarter_turn (f := reflectionAmplitude A B b)
    (reflectionAmplitude_differentiableAt hA hB hb) (norm_reflectionAmplitude_le hA hB hb) n hR hI
  simp_rw [reflectionAmplitude_on_imaginary] at h
  exact h

private theorem reflectionTerm_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (n : ℕ) {C : ℂ} (hR : 0 < C.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^n*Complex.exp (-C*(t:ℂ))*
      scaleStirling A B (((b*t:ℝ):ℂ)*I)) (Ioi 0) := by
  let Z := -I*C
  have E : Z*I = C := by
    have t : (-I)*I = 1 := by rw [neg_mul,← pow_two,I_sq,neg_neg]
    change (-I*C)*I = C
    rw [show (-I*C)*I = ((-I)*I)*C by ring,t,one_mul]
  have h := rotatedIntegrand_integrable (f := reflectionAmplitude A B b)
    (n := n) (w := Z) (z := I) (reflectionAmplitude_differentiableAt hA hB hb)
    (norm_reflectionAmplitude_le hA hB hb)
    (by simp) I_ne_zero (E ▸ hR)
  unfold rotatedIntegrand at h
  simp_rw [E,reflectionAmplitude_on_imaginary] at h
  exact h

theorem reflection_difference_rotate {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (n : ℕ) {C : ℂ} (hR : 0 < C.re) (hI : 0 < C.im) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^n*scaleStirling A B (((b*t:ℝ):ℂ)*I)*
      (Complex.exp (-C*(t:ℂ))-Complex.exp (-(C+(δ:ℂ))*(t:ℂ)))) =
      (-I)^(n+1)*(reflectionRayIntegral A B b n C-reflectionRayIntegral A B b n (C+(δ:ℂ))) := by
  let D := fun (z : ℂ) (t : ℝ) =>
    (t:ℂ)^n*Complex.exp (-z*(t:ℂ))*scaleStirling A B (((b*t:ℝ):ℂ)*I)
  have h₂ : 0 < (C+(δ:ℂ)).re := by rw [add_re,ofReal_re]; positivity
  have h₃ : 0 < (C+(δ:ℂ)).im := by simpa only [add_im,ofReal_im,add_zero] using hI
  calc
    _ = ∫ t in Ioi (0:ℝ), D C t-D (C+(δ:ℂ)) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      unfold D
      ring
    _ = _ := by
      rw [integral_sub (reflectionTerm_integrable hA hB hb n hR) (reflectionTerm_integrable hA hB hb n h₂)]
      rw [show (∫ t in Ioi (0:ℝ), D C t) = _ from reflectionRayIntegral_rotate hA hB hb n hR hI,
        show (∫ t in Ioi (0:ℝ), D (C+(δ:ℂ)) t) = _ from reflectionRayIntegral_rotate hA hB hb n h₂ h₃]
      ring

end GLZ.PositivePhase
