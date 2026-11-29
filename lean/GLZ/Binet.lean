module

public import GLZ.BinetLaplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Binet's second integral for Gamma on the right half-plane. The real
identity follows from Bohr–Mollerup and the factorial Stirling limit. -/

@[expose] public section

namespace GLZ.Binet

open Set MeasureTheory Filter
open scoped Topology

private theorem exp_difference_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => t⁻¹*(Real.exp (-x*t)-Real.exp (-(x+1)*t))) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).mono'
  · exact (by fun_prop : Measurable (fun t : ℝ =>
      t⁻¹*(Real.exp (-x*t)-Real.exp (-(x+1)*t)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
    have tp : 0 < t := ht
    have E : Real.exp (-(x+1)*t) = Real.exp (-x*t)*Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    rw [E, ← mul_one_sub, Real.norm_eq_abs, mul_left_comm, ← div_eq_inv_mul]
    have h0 : 0 ≤ (1-Real.exp (-t))/t := by
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) tp.le
    have h1 : (1-Real.exp (-t))/t ≤ 1 := by
      apply (div_le_one tp).mpr
      linarith [Real.add_one_le_exp (-t)]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1

private theorem exp_difference_integral {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0:ℝ), t⁻¹*(Real.exp (-x*t)-Real.exp (-(x+1)*t))) =
      Real.log ((x+1)/x) := by
  let f (t : ℝ) := Real.exp (-t)
  have fc : Continuous f := by unfold f; fun_prop
  have fi : LocallyIntegrableOn f (Ioi 0) volume :=
    fc.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have lim₀ : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : ContinuousWithinAt f (Ioi 0) 0 := fc.continuousAt.continuousWithinAt
    have h' : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := h
    simpa only [f, neg_zero, Real.exp_zero] using h'
  have limTop : Tendsto f atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have int : IntegrableOn (fun t : ℝ => t⁻¹ • (f (x*t)-f ((x+1)*t))) (Ioi 0) := by
    simpa only [f, smul_eq_mul, neg_mul] using exp_difference_integrable hx
  simpa only [f, smul_eq_mul, neg_mul, sub_zero, mul_one] using
    Frullani.integral_Ioi_eq fi hx (by positivity : 0 < x+1) lim₀ limTop int

private theorem moment_one_sub {x : ℝ} (hx : 0 < x) :
    realMoment 1 x-realMoment 1 (x+1) =
      (1/x+1/(x+1))/2-Real.log ((x+1)/x) := by
  have hx₁ : 0 < x+1 := by positivity
  have int₁ := real_integrand_integrable hx 1
  have int₂ := real_integrand_integrable hx₁ 1
  have exp₁ := integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0
  have exp₂ := integrableOn_exp_mul_Ioi (neg_neg_of_pos hx₁) 0
  unfold realMoment
  rw [← integral_sub int₁ int₂]
  have eq : (fun t : ℝ => density 1 t*Real.exp (-x*t)-density 1 t*Real.exp (-(x+1)*t))
      =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (Real.exp (-x*t)+Real.exp (-(x+1)*t))/2 -
        t⁻¹*(Real.exp (-x*t)-Real.exp (-(x+1)*t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
    have tp : 0 < t := ht
    have E : Real.exp (-(x+1)*t) = Real.exp (-x*t)*Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    have D : density 1 t = kernel t := by rw [density, pow_one, div_mul_cancel₀ _ tp.ne']
    rw [D, E]
    linear_combination Real.exp (-x*t)*kernel_mul_sub_exp tp
  have ep : IntegrableOn (fun t => (Real.exp (-x*t)+Real.exp (-(x+1)*t))/2) (Ioi 0) :=
    (exp₁.add exp₂).div_const 2
  rw [integral_congr_ae eq, integral_sub ep (exp_difference_integrable hx),
    exp_difference_integral hx, integral_div, integral_add exp₁ exp₂,
    integral_exp_mul_Ioi (neg_neg_of_pos hx), integral_exp_mul_Ioi (neg_neg_of_pos hx₁)]
  simp
  rw [show (-1:ℝ)+ -x = -(x+1) by ring, div_neg]
  simp only [neg_div, neg_neg, one_div]

private noncomputable def L (x : ℝ) : ℝ := (x-1/2)*Real.log x-x+realMoment 0 x

private noncomputable def L' (x : ℝ) : ℝ := Real.log x-(1/2)/x-realMoment 1 x

private theorem L_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt L (L' x) x := by
  have D : HasDerivAt L _ x :=
    ((((hasDerivAt_id x).sub_const (1/2)).mul (Real.hasDerivAt_log hx.ne')).sub
      (hasDerivAt_id x)).add (realMoment_deriv hx 0)
  convert D using 1
  simp only [L', id_eq, one_mul]
  field_simp
  ring

private theorem L'_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt L' (x⁻¹+(1/2)/x^2+realMoment 2 x) x := by
  have D : HasDerivAt L' _ x :=
    ((Real.hasDerivAt_log hx.ne').sub ((hasDerivAt_const x (1/2:ℝ)).div
      (hasDerivAt_id x) hx.ne')).sub (realMoment_deriv hx 1)
  convert D using 1
  simp only [id_eq, zero_mul]
  ring

private theorem L_convex : ConvexOn ℝ (Ioi 0) L := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0:ℝ))
    (f' := L') (f'' := fun x => x⁻¹+(1/2)/x^2+realMoment 2 x)
  · exact fun x hx => (L_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (L_deriv hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (L'_deriv hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hp : 0 < x := hx
    exact add_nonneg (by positivity) (realMoment_nonneg 2 x)

private noncomputable def shiftError (x : ℝ) : ℝ := L (x+1)-L x-Real.log x

private theorem shiftError_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt shiftError 0 x := by
  have E : HasDerivAt (fun t => L (t+1)) (L' (x+1)) x := by
    have h := (L_deriv (show 0 < x+1 by positivity)).comp x ((hasDerivAt_id x).add_const 1)
    have h' : HasDerivAt (fun t => L (t+1)) (L' (x+1)*1) x := h
    simpa only [mul_one] using h'
  have D : HasDerivAt shiftError _ x := (E.sub (L_deriv hx)).sub (Real.hasDerivAt_log hx.ne')
  convert D using 1
  have h := moment_one_sub hx
  rw [Real.log_div (by positivity) hx.ne'] at h
  simp only [L']
  linear_combination -h

private theorem realMoment_tendsto_zero : Tendsto (realMoment 0) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1/(12*x)) atTop (𝓝 0) := by
    convert tendsto_inv_atTop_zero.const_mul (1/12:ℝ) using 1
    · ext x
      ring
    · simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (realMoment_nonneg 0))
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hx => realMoment_zero_bound hx)

private theorem logarithmic_difference_tendsto :
    Tendsto (fun x : ℝ => (x+1/2)*Real.log ((x+1)/x)-1) atTop (𝓝 0) := by
  have low : Tendsto (fun x : ℝ => -((1/2:ℝ)*x⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (1/2:ℝ)).neg
  have high : Tendsto (fun x : ℝ => (1/2:ℝ)*x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1/2:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have ep : 0 < (x+1)/x := by positivity
    have lo := Real.one_sub_inv_le_log_of_pos ep
    have e : 1-((x+1)/x)⁻¹ = 1/(x+1) := by field_simp; ring
    rw [e] at lo
    have h := mul_le_mul_of_nonneg_left lo (show 0 ≤ x+1/2 by positivity)
    have e₂ : (x+1/2)*(1/(x+1))-1 = -((1/2:ℝ)*(x+1)⁻¹) := by field_simp; ring
    apply le_trans _ (sub_le_sub_right h 1)
    rw [e₂, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hx (by linarith)) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have up := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    have e : (x+1)/x-1 = x⁻¹ := by field_simp; ring
    rw [e] at up
    have h := sub_le_sub_right (mul_le_mul_of_nonneg_left up
      (show 0 ≤ x+1/2 by positivity)) 1
    have e₂ : (x+1/2)*x⁻¹-1 = (1/2:ℝ)*x⁻¹ := by field_simp; ring
    exact h.trans_eq e₂

private theorem shiftError_eq_zero {x : ℝ} (hx : 0 < x) : shiftError x = 0 := by
  have diff : DifferentiableOn ℝ shiftError (Ioi 0) :=
    fun _ h => (shiftError_deriv h).differentiableAt.differentiableWithinAt
  have const (y : ℝ) (hy : 0 < y) : shiftError y = shiftError x :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected diff
      (fun _ hw => (shiftError_deriv hw).deriv) hy hx
  have h₁ : Tendsto shiftError atTop (𝓝 (shiftError x)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℝ)).mono fun y hy => (const y hy).symm)
  have h₂ : Tendsto shiftError atTop (𝓝 0) := by
    have tm := realMoment_tendsto_zero
    have tp : Tendsto (fun x : ℝ => realMoment 0 (x+1)) atTop (𝓝 0) :=
      tm.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_id)
    have lim := logarithmic_difference_tendsto.add (tp.sub tm)
    simpa only [zero_add, sub_self] using lim.congr' ((eventually_gt_atTop (0:ℝ)).mono fun y hy => by
      unfold shiftError L
      rw [Real.log_div (by positivity) hy.ne']
      ring)
  exact tendsto_nhds_unique h₁ h₂

private theorem log_Gamma_real {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma x) = L x-L 1 := by
  let f (t : ℝ) := Real.exp (L t-L 1)
  have cv : ConvexOn ℝ (Ioi 0) (Real.log ∘ f) := by
    have eq : Real.log ∘ f = L + (fun _ => -L 1) := by
      funext t
      change Real.log (Real.exp (L t-L 1)) = L t+-L 1
      rw [Real.log_exp, sub_eq_add_neg]
    rw [eq]
    exact L_convex.add_const (-L 1)
  have step {t : ℝ} (ht : 0 < t) : f (t+1) = t*f t := by
    have e := shiftError_eq_zero ht
    unfold shiftError at e
    have e' : L (t+1)-L 1 = Real.log t+(L t-L 1) := by linarith
    change Real.exp (L (t+1)-L 1) = t*Real.exp (L t-L 1)
    rw [e', Real.exp_add, Real.exp_log ht]
  have hf := Real.eq_Gamma_of_log_convex cv (@step) (fun {_} _ => Real.exp_pos _) (by simp [f])
  have e := congrArg Real.log (hf hx)
  simpa only [f, Real.log_exp] using e.symm

private theorem log_Gamma_add_one_real {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x+1)) = (x+1/2)*Real.log x-x+realMoment 0 x-L 1 := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',
    log_Gamma_real hx, L]
  ring

private theorem normalizing_constant : -L 1 = Real.log (Real.sqrt Real.pi)+Real.log 2/2 := by
  have sqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h₁ := (Real.continuousAt_log sqp.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have h₂ : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (0-L 1-Real.log 2/2)) := by
    have h := (realMoment_tendsto_zero.comp tendsto_natCast_atTop_atTop).sub_const (L 1)
    refine (h.sub_const (Real.log 2/2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    rw [Stirling.log_stirlingSeq_formula, Real.log_div hp.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne',
      ← Real.Gamma_nat_eq_factorial, log_Gamma_add_one_real hp]
    simp only [Function.comp_apply]
    ring
  have eq := tendsto_nhds_unique h₂ h₁
  linarith

/-- Analytic normalization of Gamma, with the remainder given by Binet's
second integral. The logarithm here is the principal logarithm. -/
theorem gamma_add_one_binet {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma (z+1) =
      Complex.exp ((z+1/2)*Complex.log z-z+
        ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+moment 0 z) := by
  let U := {w : ℂ | 0 < w.re}
  let f (w : ℂ) := Complex.Gamma (w+1)
  let g (w : ℂ) := Complex.exp ((w+1/2)*Complex.log w-w+
        ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+moment 0 w)
  have ou : IsOpen U := Complex.isOpen_re_gt 0
  have fa : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ ou
    intro w hw
    have h : ∀ n : ℕ, w+1 ≠ -(n:ℂ) := by
      intro n he
      have eq := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at eq
      have hp : 0 < w.re := hw
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((Complex.differentiableAt_Gamma _ h).comp w
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have ga : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ ou
    intro w hw
    have hlog := Complex.differentiableAt_log (show w ∈ Complex.slitPlane from Or.inl hw)
    have hm := (moment_deriv hw 0).differentiableAt
    exact (((((differentiableAt_id.add_const (1/2)).mul hlog).sub
      differentiableAt_id).add_const _).add hm).cexp.differentiableWithinAt
  have hReal (t : ℝ) (ht : 0 < t) : f t = g t := by
    unfold f g
    rw [show (t:ℂ)+1 = ((t+1:ℝ):ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, moment_ofReal, ← Complex.ofReal_log ht.le]
    have ee : ((t:ℂ)+1/2)*(Real.log t:ℂ)-(t:ℂ)+
        ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+(realMoment 0 t:ℂ) =
        ((Real.log (Real.Gamma (t+1)):ℝ):ℂ) := by
      rw [log_Gamma_add_one_real ht]
      push_cast
      have K := congrArg Complex.ofReal normalizing_constant
      push_cast at K
      linear_combination -K
    rw [ee, ← Complex.ofReal_exp, Real.exp_log (Real.Gamma_pos_of_pos (by positivity))]
  have lim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have h : ({1}ᶜ : Set ℝ) ∈ 𝓝[≠] (1:ℝ) := self_mem_nhdsWithin
      filter_upwards [h] with t ht
      simpa using ht
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] (1:ℝ), 0 < t :=
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have eqNear : ∃ᶠ w in 𝓝[≠] (1:ℂ), f w = g w :=
    lim.frequently ((hNear.mono hReal).frequently)
  exact fa.eqOn_of_preconnected_of_frequently_eq ga (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by simp [U]) eqNear hz

end GLZ.Binet
