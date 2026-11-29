module

public import GLZ.BetaSectorReal
public import GLZ.BetaDensityLaplace
public import GLZ.ParametricHolomorphic
public import GLZ.GammaRadialTail
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The continuation of the Beta Laplace transform agrees on every
admissible ray by holomorphic dependence on the scale and real rescaling. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Metric Set Filter MeasureTheory GLZ.GammaExpectation
open scoped Topology

noncomputable def betaSectorLaplaceRate (ζ z : ℂ) : ℝ := (ζ*z).re+z.re/2

def betaSectorLaplaceDomain (ζ : ℂ) : Set ℂ := betaTimeSector ∩ {z | 0 < betaSectorLaplaceRate ζ z}

noncomputable def betaSectorLaplaceDensity (g : ℝ) (ζ z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-ζ*(z*(t:ℂ)))*betaSectorDensity g (z*(t:ℂ))

noncomputable def betaSectorLaplace (g : ℝ) (ζ z : ℂ) : ℂ :=
  z*(∫ t in Ioi (0:ℝ), betaSectorLaplaceDensity g ζ z t)

theorem betaTimeSector_real_scale {z : ℂ} (hz : z ∈ betaTimeSector) {t : ℝ} (ht : 0 < t) :
    z*(t:ℂ) ∈ betaTimeSector := by
  change 0 < (z*(t:ℂ)).re ∧ |(z*(t:ℂ)).im| < (11/10)*(z*(t:ℂ)).re
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_add,abs_mul,abs_of_pos ht]
  exact ⟨mul_pos hz.1 ht,(mul_lt_mul_of_pos_right hz.2 ht).trans_eq (by ring)⟩

private theorem betaSectorLaplaceRate_continuous (ζ : ℂ) :
    Continuous (betaSectorLaplaceRate ζ) := by
  unfold betaSectorLaplaceRate
  fun_prop

private theorem betaSectorLaplaceRate_add (ζ z w : ℂ) :
    betaSectorLaplaceRate ζ (z+w) = betaSectorLaplaceRate ζ z+betaSectorLaplaceRate ζ w := by
  unfold betaSectorLaplaceRate
  rw [mul_add,add_re,add_re]
  ring

private theorem betaSectorLaplaceRate_real_scale (ζ z : ℂ) (r : ℝ) :
    betaSectorLaplaceRate ζ (z*(r:ℂ)) = betaSectorLaplaceRate ζ z*r := by
  unfold betaSectorLaplaceRate
  rw [← mul_assoc ζ z]
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  ring

private theorem betaSectorLaplaceDomain_convex (ζ : ℂ) : Convex ℝ (betaSectorLaplaceDomain ζ) := by
  apply betaTimeSector_convex.inter
  intro z hz w hw a b ha hb hab
  change 0 < betaSectorLaplaceRate ζ (a • z+b • w)
  rw [betaSectorLaplaceRate_add,Complex.real_smul,Complex.real_smul,
    mul_comm (a:ℂ) z,mul_comm (b:ℂ) w,
    betaSectorLaplaceRate_real_scale,betaSectorLaplaceRate_real_scale]
  have zpos : 0 < betaSectorLaplaceRate ζ z := hz
  have wpos : 0 < betaSectorLaplaceRate ζ w := hw
  have h : 0 < a ∨ 0 < b := by by_contra! h; linarith only [hab,h.1,h.2]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos zpos h) (mul_nonneg wpos.le hb)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg zpos.le ha) (mul_pos wpos h)

private theorem one_div_sqrt_min_scale {z : ℂ} {l t : ℝ} (hl : 0 < l)
    (hz : l ≤ ‖z‖) (ht : 0 < t) :
    1/Real.sqrt (min 1 (‖z‖*t)) ≤ 1+(Real.sqrt l)⁻¹*t^(-(1/2):ℝ) := by
  have p : 0 < ‖z‖ := hl.trans_le hz
  rcases le_or_gt (‖z‖*t) 1 with h | h
  · rw [min_eq_right h,Real.sqrt_mul p.le,one_div,mul_inv,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow]
    have a := inv_anti₀ (Real.sqrt_pos.mpr hl) (Real.sqrt_le_sqrt hz)
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by linarith)
  · rw [min_eq_left h.le,Real.sqrt_one,div_one]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.rpow_nonneg ht.le _))

private noncomputable def betaSectorLaplaceEnvelope (l r t : ℝ) : ℝ :=
  450*(gammaRadialWeight 1 r t+(Real.sqrt l)⁻¹*gammaRadialWeight (1/2) r t)

private theorem betaSectorLaplaceEnvelope_integrable {l r : ℝ} (hr : 0 < r) :
    IntegrableOn (betaSectorLaplaceEnvelope l r) (Ioi 0) := by
  have i := gammaRadialWeight_integrable zero_lt_one hr
  have j := gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) hr
  exact (i.add (j.const_mul (Real.sqrt l)⁻¹)).const_mul 450

private theorem norm_betaSectorLaplaceDensity_le {g l r : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (hl : 0 < l) {ζ z : ℂ} (hz : z ∈ betaTimeSector) (zL : l ≤ ‖z‖)
    (hr : r ≤ betaSectorLaplaceRate ζ z) {t : ℝ} (ht : 0 < t) :
    ‖betaSectorLaplaceDensity g ζ z t‖ ≤ betaSectorLaplaceEnvelope l r t := by
  have N : ‖z*(t:ℂ)‖ = ‖z‖*t := by rw [norm_mul,norm_real,Real.norm_of_nonneg ht.le]
  have re (w : ℂ) : (w*(t:ℂ)).re = w.re*t := by simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have D := norm_betaSectorDensity_decay hg (betaTimeSector_real_scale hz ht)
  rw [N,re] at D
  have d := mul_le_mul_of_nonneg_left D (Real.exp_pos (-(ζ*z).re*t)).le
  have e : Real.exp (-(ζ*z).re*t)*(450*Real.exp (-(z.re*t)/2)/Real.sqrt (min 1 (‖z‖*t))) =
      (450*Real.exp (-betaSectorLaplaceRate ζ z*t))*(1/Real.sqrt (min 1 (‖z‖*t))) := by
    rw [show Real.exp (-(ζ*z).re*t)*(450*Real.exp (-(z.re*t)/2)/Real.sqrt (min 1 (‖z‖*t))) =
      (450*(Real.exp (-(ζ*z).re*t)*Real.exp (-(z.re*t)/2)))*(1/Real.sqrt (min 1 (‖z‖*t))) by ring,
      ← Real.exp_add,show -(ζ*z).re*t+(-(z.re*t)/2) = -betaSectorLaplaceRate ζ z*t by
        unfold betaSectorLaplaceRate
        ring]
  have U : Real.exp (-betaSectorLaplaceRate ζ z*t) ≤ Real.exp (-r*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) ht.le)
  unfold betaSectorLaplaceDensity
  rw [norm_mul,norm_exp,neg_mul,neg_re,← mul_assoc ζ z,re,← neg_mul]
  refine d.trans (e.trans_le ?_)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left U (by norm_num))
    (one_div_sqrt_min_scale hl zL ht) (by positivity) (by positivity)).trans_eq ?_
  unfold betaSectorLaplaceEnvelope gammaRadialWeight
  rw [sub_self,Real.rpow_zero,one_mul,show (1/2-1:ℝ) = -(1/2) by norm_num]
  ring

private theorem betaSectorLaplaceDensity_measurable {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (ζ : ℂ) {z : ℂ} (hz : z ∈ betaTimeSector) :
    AEStronglyMeasurable (betaSectorLaplaceDensity g ζ z) (volume.restrict (Ioi (0:ℝ))) := by
  have c : ContinuousOn (fun t : ℝ => betaSectorDensity g (z*(t:ℂ))) (Ioi 0) :=
    (betaSectorDensity_analytic hg).continuousOn.comp (by fun_prop)
      (fun t ht => betaTimeSector_real_scale hz (show 0 < t from ht))
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  unfold betaSectorLaplaceDensity
  exact ContinuousOn.mul (by fun_prop) c

theorem betaSectorLaplaceDensity_integrable {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {ζ z : ℂ} (hz : z ∈ betaSectorLaplaceDomain ζ) :
    IntegrableOn (betaSectorLaplaceDensity g ζ z) (Ioi 0) := by
  apply (betaSectorLaplaceEnvelope_integrable (l := z.re) (show 0 < betaSectorLaplaceRate ζ z from hz.2)).mono'
    (betaSectorLaplaceDensity_measurable hg ζ hz.1)
  filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
  exact norm_betaSectorLaplaceDensity_le hg hz.1.1 hz.1 (re_le_norm z) le_rfl ht

theorem betaSectorLaplace_uniform_bound {z : ℂ} (hz : z ∈ betaTimeSector) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : ℝ}, g ∈ Icc (0:ℝ) 1 → ∀ {ζ : ℂ}, 0 ≤ (ζ*z).re →
      ‖betaSectorLaplace g ζ z‖ ≤ C := by
  let W := betaSectorLaplaceEnvelope z.re (z.re/2)
  have p : 0 < z.re := hz.1
  have iW : IntegrableOn W (Ioi 0) := betaSectorLaplaceEnvelope_integrable (half_pos p)
  have w : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ W t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
    unfold W betaSectorLaplaceEnvelope gammaRadialWeight
    exact mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)))
  refine ⟨‖z‖*(∫ t in Ioi (0:ℝ), W t),mul_nonneg (norm_nonneg _) (integral_nonneg_of_ae w),?_⟩
  intro g hg ζ h
  unfold betaSectorLaplace
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le iW
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact norm_betaSectorLaplaceDensity_le hg p hz (re_le_norm z) (le_add_of_nonneg_left h) ht

private theorem betaSectorLaplace_differentiable_scale {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {ζ z : ℂ} (hz : z ∈ betaSectorLaplaceDomain ζ) :
    DifferentiableAt ℂ (betaSectorLaplace g ζ) z := by
  let L := z.re/2
  let R := betaSectorLaplaceRate ζ z/2
  let U : Set ℂ := betaTimeSector ∩ {w | L < w.re} ∩ {w | R < betaSectorLaplaceRate ζ w}
  have lp : 0 < L := half_pos hz.1.1
  have rp : 0 < R := half_pos hz.2
  have u : z ∈ U := ⟨⟨hz.1,half_lt_self hz.1.1⟩,
    show R < betaSectorLaplaceRate ζ z from half_lt_self
      (show 0 < betaSectorLaplaceRate ζ z from hz.2)⟩
  have o : IsOpen U :=
    (betaTimeSector_open.inter (isOpen_lt continuous_const continuous_re)).inter
      (isOpen_lt continuous_const (betaSectorLaplaceRate_continuous ζ))
  obtain ⟨d,dp,dU⟩ := Metric.isOpen_iff.mp o z u
  let δ := d/2
  have δp : 0 < δ := half_pos dp
  have W {w : ℂ} (hw : w ∈ ball z (2*δ)) : w ∈ U := dU (by
    simpa only [show 2*δ = d by unfold δ; ring] using hw)
  unfold betaSectorLaplace
  apply differentiableAt_id.mul
  apply differentiableAt_integral_of_dominated_holomorphic δp
    (fun w hw => betaSectorLaplaceDensity_measurable hg ζ (W hw).1.1) _ _
    (betaSectorLaplaceEnvelope_integrable (l := L) rp)
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht w hw
    have D := (betaSectorDensity_analytic hg _ (betaTimeSector_real_scale (W hw).1.1 ht)).differentiableAt
    have D' := D.comp w (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => u*(t:ℂ)) w)
    exact ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ => Complex.exp (-ζ*(u*(t:ℂ)))) w).mul D').differentiableWithinAt
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht w hw
    exact norm_betaSectorLaplaceDensity_le hg lp (W hw).1.1
      ((W hw).1.2.le.trans (re_le_norm w)) (W hw).2.le ht

private theorem betaSectorLaplace_real_scale (g : ℝ) (ζ z : ℂ) {a : ℝ} (ha : 0 < a) :
    betaSectorLaplace g ζ (z*(a:ℂ)) = betaSectorLaplace g ζ z := by
  have e (t : ℝ) : betaSectorLaplaceDensity g ζ (z*(a:ℂ)) t =
      betaSectorLaplaceDensity g ζ z (a*t) := by
    simp only [betaSectorLaplaceDensity,ofReal_mul,mul_assoc]
  unfold betaSectorLaplace
  simp_rw [e]
  rw [integral_comp_mul_left_Ioi _ 0 ha,mul_zero,Complex.real_smul,ofReal_inv]
  field_simp [ofReal_ne_zero.mpr ha.ne'] <;> ring

private theorem betaSectorLaplace_deriv_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {ζ z : ℂ} (hz : z ∈ betaSectorLaplaceDomain ζ) :
    deriv (betaSectorLaplace g ζ) z = 0 := by
  let F := betaSectorLaplace g ζ
  let L (a : ℝ) := z*(a:ℂ)
  have eq : L 1 = z := by simp [L]
  have dL : HasDerivAt L z 1 := by
    have b : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 1 := Complex.ofRealCLM.hasDerivAt
    simpa only [L,mul_one] using b.const_mul z
  have d := (betaSectorLaplace_differentiable_scale hg hz).hasDerivAt
  have H := (eq.symm ▸ d : HasDerivAt F (deriv F z) (L 1)).scomp 1 dL
  have e : (fun _ : ℝ => F z) =ᶠ[𝓝 (1:ℝ)] F ∘ L := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with a ha
    exact (betaSectorLaplace_real_scale g ζ z ha).symm
  have k := ((hasDerivAt_const (1:ℝ) (F z)).congr_of_eventuallyEq e.symm).unique H
  change 0 = z*deriv F z at k
  have zn : z ≠ 0 := fun q => (show 0 < z.re from hz.1.1).ne' (by rw [q,zero_re])
  exact (mul_eq_zero.mp k.symm).resolve_left zn

theorem betaSectorLaplace_eq {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {ζ z₀ z₁ : ℂ}
    (h₀ : z₀ ∈ betaSectorLaplaceDomain ζ) (h₁ : z₁ ∈ betaSectorLaplaceDomain ζ) :
    betaSectorLaplace g ζ z₁ = betaSectorLaplace g ζ z₀ := by
  have A := Convex.norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun _ h => betaSectorLaplace_differentiable_scale hg h)
    (fun _ h => by rw [betaSectorLaplace_deriv_zero hg h,norm_zero])
    (betaSectorLaplaceDomain_convex ζ) h₀ h₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using A))

theorem betaSectorLaplace_analytic_parameter {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ betaTimeSector) :
    AnalyticOnNhd ℂ (fun ζ => betaSectorLaplace g ζ z) {ζ | 0 < betaSectorLaplaceRate ζ z} := by
  let S := {ζ | 0 < betaSectorLaplaceRate ζ z}
  have l : 0 < z.re := hz.1
  have c : Continuous (fun ζ => betaSectorLaplaceRate ζ z) := by
    unfold betaSectorLaplaceRate
    fun_prop
  have o : IsOpen S := isOpen_lt continuous_const c
  apply DifferentiableOn.analyticOnNhd _ o
  intro ζ (ht : 0 < betaSectorLaplaceRate ζ z)
  let r := betaSectorLaplaceRate ζ z/2
  let U := {w | r < betaSectorLaplaceRate w z}
  have rp : 0 < r := half_pos ht
  have u : ζ ∈ U := half_lt_self ht
  have o' : IsOpen U := isOpen_lt continuous_const c
  obtain ⟨δ,p,sub⟩ := Metric.isOpen_iff.mp o' ζ u
  let ε := δ/2
  have E : 0 < ε := half_pos p
  have W {w : ℂ} (hw : w ∈ ball ζ (2*ε)) : r ≤ betaSectorLaplaceRate w z := by
    have k : w ∈ U := sub (by simpa only [show 2*ε = δ by unfold ε; ring] using hw)
    exact (show r < betaSectorLaplaceRate w z from k).le
  apply DifferentiableAt.differentiableWithinAt
  unfold betaSectorLaplace
  apply DifferentiableAt.const_mul
  apply differentiableAt_integral_of_dominated_holomorphic E
    (fun w _ => betaSectorLaplaceDensity_measurable hg w hz) _ _
    (betaSectorLaplaceEnvelope_integrable (l := z.re) rp)
  · filter_upwards with t w _
    unfold betaSectorLaplaceDensity
    fun_prop
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht w hw
    exact norm_betaSectorLaplaceDensity_le hg l hz (re_le_norm z) (W hw) ht

theorem centeredBeta_eq_sectorLaplace {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {ζ : ℂ} (hζ : 0 ≤ ζ.re)
    {z : ℂ} (hz : z ∈ betaSectorLaplaceDomain ζ) :
    centeredBeta g ζ = betaSectorLaplace g ζ z := by
  have h₁ : (1:ℂ) ∈ betaSectorLaplaceDomain ζ := by
    refine ⟨?_,?_⟩
    · change 0 < (1:ℂ).re ∧ |(1:ℂ).im| < (11/10)*(1:ℂ).re
      norm_num
    · change 0 < betaSectorLaplaceRate ζ 1
      unfold betaSectorLaplaceRate
      simp only [mul_one,one_re]
      linarith only [hζ]
  rw [betaSectorLaplace_eq hg h₁ hz]
  have hG : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; exact hg.2
  rw [(centeredBeta_density hG hζ).2,betaSectorLaplace,one_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  simp only [betaSectorLaplaceDensity,one_mul,betaSectorDensity_ofReal hg ht]
  ring

end GLZ.WaveNodes
