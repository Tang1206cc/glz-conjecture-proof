module

public import GLZ.BinetLaplace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sector-independent bounds for Binet's integral and its first derivative.
The real kernels have bounded variation; integration by parts supplies the
factor of the complex parameter. -/

@[expose] public section

namespace GLZ.Binet

open MeasureTheory Set Filter Complex
open scoped Topology

private theorem divKernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ kernel t/t :=
  div_nonneg (kernel_nonneg ht) ht.le

private theorem kernel_limit :
    Tendsto kernel atTop (𝓝 (1/2:ℝ)) := by
  have expSub : Tendsto (fun t : ℝ => Real.exp t-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1:ℝ) Real.tendsto_exp_atTop
  have invExp : Tendsto (fun t : ℝ => (Real.exp t-1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp expSub
  have h := ((tendsto_const_nhds (x := (1/2:ℝ))).add invExp).sub
    (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa only [add_zero, sub_zero, one_div] using h.congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => by
      simpa only [one_div] using (kernel_eq_exp ht).symm)

private theorem divKernel_limit :
    Tendsto (fun t => kernel t/t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (1/2:ℝ)*t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (1/2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ ht => divKernel_nonneg ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (kernel_le_half ht) ht.le

private theorem exp_norm (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z*(t:ℂ))‖ = Real.exp (-z.re*t) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem exp_norm_le_one {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-z*(t:ℂ))‖ ≤ 1 := by
  rw [exp_norm, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht

private theorem laplace_tail_bound {f f' : ℝ → ℝ} {z : ℂ} (hz : 0 < z.re)
    {a C : ℝ} (ha : 0 < a) (hf : ∀ t ≥ a, 0 ≤ f t ∧ f t ≤ C)
    (hd : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hi : IntegrableOn (fun t => (f t:ℂ)*Complex.exp (-z*(t:ℂ))) (Ioi a))
    (hi' : IntegrableOn f' (Ioi a)) :
    ‖z*(∫ t in Ioi a, (f t:ℂ)*Complex.exp (-z*(t:ℂ)))‖ ≤
      f a+∫ t in Ioi a, |f' t| := by
  let E (t : ℝ) := Complex.exp (-z*(t:ℂ))
  let G (t : ℝ) := (f t:ℂ)*E t
  let A (t : ℝ) := (f' t:ℂ)*E t
  have derivE (t : ℝ) : HasDerivAt E (-z*E t) t := by
    have D : HasDerivAt E _ t := (Complex.ofRealCLM.hasDerivAt.const_mul (-z)).cexp
    simpa only [E, Complex.ofRealCLM_apply, ofReal_one, mul_one,
      mul_comm (Complex.exp (-z*(t:ℂ))) (-z)] using D
  have derivG (t : ℝ) (ht : t ∈ Ici a) : HasDerivAt G (A t-z*G t) t := by
    have D : HasDerivAt G _ t := (hd t ht).ofReal_comp.mul (derivE t)
    convert D using 1
    dsimp [A,G]
    ring
  have intA : IntegrableOn A (Ioi a) := by
    apply hi'.norm.mono'
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hi'.aestronglyMeasurable).mul
        (by unfold E; fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi a) (μ := volume)] with t ht
      change ‖(f' t:ℂ)*E t‖ ≤ ‖f' t‖
      rw [norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_norm_le_one hz (ha.trans ht).le)
  have intD : IntegrableOn (fun t => A t-z*G t) (Ioi a) :=
    intA.sub (hi.const_mul z)
  have lim : Tendsto G atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h : Tendsto (fun t : ℝ => C*Real.exp (-z.re*t)) atTop (𝓝 0) := by
      have he := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hz)).mpr tendsto_id)
      simpa using he.const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [eventually_ge_atTop a] with t ht
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf t ht).1, exp_norm]
    exact mul_le_mul_of_nonneg_right (hf t ht).2 (Real.exp_pos _).le
  have ibp := integral_Ioi_of_hasDerivAt_of_tendsto' derivG intD lim
  rw [integral_sub intA (hi.const_mul z), integral_const_mul, zero_sub] at ibp
  have e : z*(∫ t in Ioi a, G t) = G a+∫ t in Ioi a, A t := by linear_combination -ibp
  change ‖z*(∫ t in Ioi a, G t)‖ ≤ _
  rw [e]
  have b₁ : ‖G a‖ ≤ f a := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf a le_rfl).1]
    exact mul_le_of_le_one_right (hf a le_rfl).1 (exp_norm_le_one hz ha.le)
  have b₂ : ‖∫ t in Ioi a, A t‖ ≤ ∫ t in Ioi a, |f' t| := by
    apply norm_integral_le_of_norm_le (by simpa only [Real.norm_eq_abs] using hi'.norm)
    filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi a) (μ := volume)] with t ht
    dsimp only [A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_norm_le_one hz (ha.trans ht).le)
  exact (norm_add_le _ _).trans (add_le_add b₁ b₂)

private theorem laplace_zero_bound {f : ℝ → ℝ} {z : ℂ} {C : ℝ}
    (hi : IntegrableOn (fun t => (f t:ℂ)*Complex.exp (-z*(t:ℂ))) (Ioi (0:ℝ)))
    (hb : ∀ a > 0, ‖z*(∫ t in Ioi a, (f t:ℂ)*Complex.exp (-z*(t:ℂ)))‖ ≤ C) :
    ‖z*(∫ t in Ioi (0:ℝ), (f t:ℂ)*Complex.exp (-z*(t:ℂ)))‖ ≤ C := by
  have h := hi.continuousWithinAt_Ici_primitive_Ioi.mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have q := (h.const_mul z).norm
  apply le_of_tendsto q
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha
  exact hb a ha

/-- The normalized logarithmic Gamma remainder is bounded by 1/(6|z|)
on the entire open right half-plane. -/
theorem norm_mul_moment_zero {z : ℂ} (hz : 0 < z.re) : ‖z*moment 0 z‖ ≤ 1/6 := by
  let f (t : ℝ) := kernel t/t
  let A (t : ℝ) := (f t:ℂ)*Complex.exp (-z*(t:ℂ))
  have h : ∀ t, integrand 0 z t = A t := by simp [integrand, density, A, f]
  have Hi : IntegrableOn A (Ioi 0) :=
    (integrand_integrable hz 0).congr (ae_of_all _ h)
  rw [moment, show integrand 0 z = A from funext h]
  apply laplace_zero_bound Hi
  intro a ha
  have hd (t : ℝ) (ht : t ≥ a) : HasDerivAt f (deriv f t) t :=
    (((kernel_differentiableAt (ha.trans_le ht)).div differentiableAt_id
      (ha.trans_le ht).ne')).hasDerivAt
  have hdneg (t : ℝ) (ht : t ∈ Ioi a) : deriv f t ≤ 0 := by
    have H : t ∈ Ioi (0:ℝ) := ha.trans ht
    have hn := (kernel_div_antitone.derivWithin_nonpos (x := t))
    rwa [derivWithin_of_isOpen isOpen_Ioi H] at hn
  have D : IntegrableOn (deriv f) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonpos' hd hdneg divKernel_limit
  have I : (∫ t in Ioi a, |deriv f t|) = f a := by
    have E := integral_Ioi_of_hasDerivAt_of_nonpos' hd hdneg divKernel_limit
    have eq : ∀ᵐ t ∂volume.restrict (Ioi a), |deriv f t| = -(deriv f t) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => abs_of_nonpos (hdneg t ht)
    rw [integral_congr_ae eq, integral_neg, E, zero_sub, neg_neg]
  have b := laplace_tail_bound hz ha
    (fun t ht => ⟨divKernel_nonneg (ha.trans_le ht), kernel_div_le (ha.trans_le ht)⟩)
    hd (Hi.mono_set (Ioi_subset_Ioi ha.le)) D
  rw [I] at b
  exact b.trans (by dsimp [f]; linarith [kernel_div_le ha])

/-- The normalized first derivative of the logarithmic Gamma remainder is
bounded by 1/2 on the entire open right half-plane. -/
theorem norm_mul_moment_one {z : ℂ} (hz : 0 < z.re) : ‖z*moment 1 z‖ ≤ 1/2 := by
  let A (t : ℝ) := (kernel t:ℂ)*Complex.exp (-z*(t:ℂ))
  have h (t : ℝ) (ht : 0 < t) : integrand 1 z t = A t := by
    have d : density 1 t = kernel t := by rw [density, pow_one, div_mul_cancel₀ _ ht.ne']
    simp [integrand, A, d]
  have eq : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), integrand 1 z t = A t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht
  have Hi : IntegrableOn A (Ioi 0) := (integrand_integrable hz 1).congr eq
  rw [moment, integral_congr_ae eq]
  apply laplace_zero_bound Hi
  intro a ha
  have hd (t : ℝ) (ht : t ≥ a) : HasDerivAt kernel (deriv kernel t) t :=
    (kernel_differentiableAt (ha.trans_le ht)).hasDerivAt
  have hdpos (t : ℝ) (ht : t ∈ Ioi a) : 0 ≤ deriv kernel t := by
    have H : t ∈ Ioi (0:ℝ) := ha.trans ht
    have hn := kernel_monotone.derivWithin_nonneg (x := t)
    rwa [derivWithin_of_isOpen isOpen_Ioi H] at hn
  have D : IntegrableOn (deriv kernel) (Ioi a) :=
    integrableOn_Ioi_deriv_of_nonneg' hd hdpos kernel_limit
  have I : (∫ t in Ioi a, |deriv kernel t|) = 1/2-kernel a := by
    have E := integral_Ioi_of_hasDerivAt_of_nonneg' hd hdpos kernel_limit
    have e : ∀ᵐ t ∂volume.restrict (Ioi a), |deriv kernel t| = deriv kernel t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => abs_of_nonneg (hdpos t ht)
    rw [integral_congr_ae e, E]
  have b := laplace_tail_bound hz ha
    (fun t ht => ⟨kernel_nonneg (ha.trans_le ht), kernel_le_half (ha.trans_le ht)⟩)
    hd (Hi.mono_set (Ioi_subset_Ioi ha.le)) D
  simpa only [I, add_sub_cancel] using b

end GLZ.Binet
