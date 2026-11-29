module

public import GLZ.PositiveComplexParameter
public import GLZ.PositiveLaplaceScales
public import GLZ.GammaLinearDamping

/-! The final radial integrand is holomorphic in the scale parameter.
Linear contour damping supplies one locally uniform integrable bound. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory Metric GLZ.Binet GLZ.ExteriorGamma

noncomputable def complexReflectionDensity (A B : ℝ) (N : ℕ) (b : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  let C := reflectionPhaseAtParameter A B b z
  let S := complexShift A b
  (t:ℂ)^N*scaleStirling A B (b*(t:ℂ))*
    (Complex.exp ((I*C)*(t:ℂ))-Complex.exp ((I*(C+S))*(t:ℂ)))

theorem complexReflectionDensity_real (A B : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (N : ℕ) (t : ℝ) (z : ℂ) :
    complexReflectionDensity A B N (b:ℂ) t z = scaledReflectionDensity A B b N 1 t z := by
  unfold complexReflectionDensity scaledReflectionDensity reflectionAmplitude
  simp only [reflectionPhaseAtParameter_real A B hb,complexShift_real,one_mul,mul_one,neg_mul,neg_neg]

private theorem radial_re (b : ℂ) (t : ℝ) : (b*(t:ℂ)).re = b.re*t := by
  rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

theorem complexReflectionDensity_differentiableAt {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (N : ℕ) {b : ℂ} (hb : 0 < b.re) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    DifferentiableAt ℂ (fun w => complexReflectionDensity A B N w t z) b := by
  have hp : 0 < (b*(t:ℂ)).re := by rw [radial_re]; positivity
  have hN : b*(t:ℂ) ≠ 0 := fun e => hp.ne' (by rw [e,zero_re])
  have dA : DifferentiableAt ℂ (fun v => scaleStirling A B (v*(t:ℂ))) b := by
    have h := (differentiableAt_scaleStirling hA hB hp.le hN).comp b
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v*(t:ℂ)) b)
    simpa only [Function.comp_def] using h
  have dS : DifferentiableAt ℂ (complexShift A) b := by unfold complexShift; fun_prop
  have dC := differentiableAt_reflectionPhaseAtParameter A B z hb
  have d₁ := ((dC.const_mul I).mul_const (t:ℂ)).cexp
  have d₂ := (((dC.add dS).const_mul I).mul_const (t:ℂ)).cexp
  exact (dA.const_mul ((t:ℂ)^N)).mul (d₁.sub d₂)

theorem norm_complexReflectionDensity_le {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (N : ℕ) {b : ℂ} (hb : 0 < b.re) {t : ℝ} (ht : 0 < t) {z : ℂ} {R : ℝ}
    (hC : R ≤ (reflectionPhaseAtParameter A B b z).im)
    (hS : R ≤ (reflectionPhaseAtParameter A B b z+complexShift A b).im) :
    ‖complexReflectionDensity A B N b t z‖ ≤
      2*Real.exp (|Real.log A-Real.log B|/2)*(t^N*Real.exp (-R*t)) := by
  let C := reflectionPhaseAtParameter A B b z
  let S := complexShift A b
  have hp : 0 < (b*(t:ℂ)).re := by rw [radial_re]; positivity
  have nz : b*(t:ℂ) ≠ 0 := fun e => hp.ne' (by rw [e,zero_re])
  have AM := norm_scaleStirling_le hA hB hp.le nz
  have E (w : ℂ) : ‖Complex.exp ((I*w)*(t:ℂ))‖ = Real.exp (-w.im*t) := by
    rw [norm_exp,radial_re]
    simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub]
  have H : ‖Complex.exp ((I*C)*(t:ℂ))-Complex.exp ((I*(C+S))*(t:ℂ))‖ ≤
      2*Real.exp (-R*t) := by
    apply (norm_sub_le _ _).trans
    rw [E,E]
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hC) ht.le),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hS) ht.le)]
  unfold complexReflectionDensity
  change ‖(t:ℂ)^N*scaleStirling A B (b*(t:ℂ))*
    (Complex.exp ((I*C)*(t:ℂ))-Complex.exp ((I*(C+S))*(t:ℂ)))‖ ≤ _
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left AM (pow_nonneg ht.le _)) H (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

private theorem complexContour_measurable {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (N : ℕ)
    {b : ℂ} (hb : 0 < b.re) {P : ℝ → ℂ} (cP : Continuous P) (S : Set ℝ) :
    AEStronglyMeasurable (fun p : ℝ×ℝ => complexReflectionDensity A B N b p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume) := by
  have C : ContinuousOn (fun t : ℝ => scaleStirling A B (b*(t:ℂ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have hp : 0 < (b*(t:ℂ)).re := by rw [radial_re]; positivity
    have nz : b*(t:ℂ) ≠ 0 := fun e => hp.ne' (by rw [e,zero_re])
    have D : ContinuousAt (fun u : ℝ => b*(u:ℂ)) t := (continuous_const.mul continuous_ofReal).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => b*(u:ℂ))
      (differentiableAt_scaleStirling hA hB hp.le nz).continuousAt D).continuousWithinAt
  have h : AEStronglyMeasurable (fun p : ℝ×ℝ => scaleStirling A B (b*(p.2:ℂ)))
      ((volume.restrict S).prod positiveVolume) :=
    (C.aestronglyMeasurable (μ := volume) measurableSet_Ioi).comp_snd
  have E : Continuous (fun p : ℝ×ℝ =>
      Complex.exp ((I*reflectionPhaseAtParameter A B b (P p.1))*(p.2:ℂ))-
        Complex.exp ((I*(reflectionPhaseAtParameter A B b (P p.1)+complexShift A b))*(p.2:ℂ))) := by
    unfold reflectionPhaseAtParameter
    fun_prop
  have A : Continuous (fun p : ℝ×ℝ => (p.2:ℂ)^N) := by fun_prop
  exact (A.aestronglyMeasurable.mul h).mul E.aestronglyMeasurable

noncomputable def complexContourIntegral (A B : ℝ) (N : ℕ) (P : ℝ → ℂ) (S : Set ℝ) (b : ℂ) : ℂ :=
  ∫ p : ℝ×ℝ, complexReflectionDensity A B N b p.2 (P p.1) ∂((volume.restrict S).prod positiveVolume)

abbrev ContourDamping (A B : ℝ) (b : ℂ) (W a : ℝ) (P : ℝ → ℂ) (S : Set ℝ) : Prop :=
  ∀ v ∈ S, W+a*|v| ≤ (reflectionPhaseAtParameter A B b (P v)).im ∧
    W+a*|v| ≤ (reflectionPhaseAtParameter A B b (P v)+complexShift A b).im

theorem complexReflectionDensity_integrable {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {N : ℕ} (hN : 2 ≤ N) {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S)
    {b : ℂ} (hb : 0 < b.re) {W a : ℝ} (hW : 0 < W) (ha : 0 < a)
    (rate : ContourDamping A B b W a P S) :
    Integrable (fun p : ℝ×ℝ => complexReflectionDensity A B N b p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume) := by
  apply integrable_of_gamma_damping hN hW ha
    (M := 2*Real.exp (|Real.log A-Real.log B|/2)) (by positivity)
    (complexContour_measurable hA hB N hb cP S)
  have V : ∀ᵐ p ∂((volume.restrict S).prod positiveVolume), p.1 ∈ S :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst).eventually (ae_restrict_mem hS)
  have T : ∀ᵐ p ∂((volume.restrict S).prod positiveVolume), 0 < p.2 :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually
      (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [V,T] with p hv ht
  exact norm_complexReflectionDensity_le hA hB N hb ht (rate p.1 hv).1 (rate p.1 hv).2

theorem complexContourIntegral_differentiableAt {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {N : ℕ} (hN : 2 ≤ N) {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S)
    {b : ℂ} {r W a : ℝ} (hr : 0 < r) (hW : 0 < W) (ha : 0 < a)
    (positive : ∀ w ∈ ball b (2*r), 0 < w.re)
    (rate : ∀ w ∈ ball b (2*r), ContourDamping A B w W a P S) :
    DifferentiableAt ℂ (complexContourIntegral A B N P S) b := by
  let μ := (volume.restrict S).prod positiveVolume
  let M := 2*Real.exp (|Real.log A-Real.log B|/2)
  have V : ∀ᵐ p ∂μ, p.1 ∈ S :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst).eventually (ae_restrict_mem hS)
  have T : ∀ᵐ p ∂μ, 0 < p.2 :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually
      (ae_restrict_mem measurableSet_Ioi)
  apply differentiableAt_integral_of_dominated_holomorphic hr (B := gammaLinearMajorant N W a M)
  · intro w hw
    exact complexContour_measurable hA hB N (positive w hw) cP S
  · filter_upwards [T] with p ht w hw
    exact (complexReflectionDensity_differentiableAt hA hB N (positive w hw) ht (P p.1)).differentiableWithinAt
  · filter_upwards [V,T] with p hv ht w hw
    obtain ⟨h₁,h₂⟩ := rate w hw p.1 hv
    have B := norm_complexReflectionDensity_le hA hB N (positive w hw) ht h₁ h₂
    exact B.trans (gammaLinearMajorant_le hN hW ha (show 0 ≤ M by unfold M; positivity) ht)
  · exact gammaLinearMajorant_integrable N hW a M S

end GLZ.PositivePhase
