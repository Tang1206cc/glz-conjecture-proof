module

public import GLZ.BetaLeadingRemainder
public import GLZ.GammaLaplace
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Integration by parts turns the real variation into a complex
Laplace error with a full factor of the inverse Laplace parameter. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

private theorem betaReference_kernel {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (betaReferenceDensity t:ℂ)*Complex.exp (-z*(t:ℂ)) = GammaLaplace.kernel (1/2) z t := by
  have h : (t:ℂ)^(((1/2:ℝ):ℂ)-1) = (betaReferenceDensity t:ℂ) := by
    rw [show ((1/2:ℝ):ℂ)-1 = -(↑(1/2:ℝ):ℂ) by norm_num,← ofReal_neg,
      ← ofReal_cpow ht.le,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,betaReferenceDensity]
  unfold GammaLaplace.kernel
  rw [h]

theorem betaLaplace_model_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {z : ℂ} (hz : 0 < z.re)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0)) :
    ‖z*(centeredBeta g z/(betaDensityLeading g:ℂ)-GammaLaplace.transform (1/2) z)‖ ≤
      ∫ t in Ioi 0, |normalizedBetaErrorSlope g t| := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let A : ℂ := betaDensityLeading g
  let E (t : ℝ) := Complex.exp (-z*(t:ℂ))
  let Q (t : ℝ) := (normalizedBetaRemainder g t:ℂ)*E t
  let S (t : ℝ) := (realBetaDensity g t:ℂ)*E t
  let U (t : ℝ) := (normalizedBetaErrorSlope g t:ℂ)*E t
  let G := GammaLaplace.kernel (1/2) z
  have g₀ : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith only [hg.2]
  have td : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have ce : Continuous E := by unfold E; fun_prop
  have en (t : ℝ) (ht : 0 ≤ t) : ‖E t‖ ≤ 1 := by
    unfold E
    rw [Complex.norm_exp,Real.exp_le_one_iff,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) ht
  have bd : ∀ᵐ t ∂μ, ‖U t‖ ≤ |normalizedBetaErrorSlope g t| := td.mono fun t ht => by
    unfold U
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (en t ht.le)
  have Srep := centeredBeta_density g₀ hz.le
  have iS : Integrable S μ := by simpa only [S,E,μ,IntegrableOn,neg_mul,mul_comm z] using Srep.1
  have Sp : (∫ t, S t ∂μ) = centeredBeta g z := by
    simpa only [S,E,μ,neg_mul,mul_comm z] using Srep.2.symm
  have iG : Integrable G μ :=
    (GammaLaplace.gamma_majorant (m := 1/2) (by norm_num) hz).mono'
      (GammaLaplace.kernel_measurable (1/2) z).aestronglyMeasurable
      (td.mono fun t ht => (GammaLaplace.norm_kernel (1/2) z ht).le)
  have qrep : Q =ᵐ[μ] fun t => A⁻¹*S t-G t := td.mono fun t ht => by
    change (normalizedBetaRemainder g t:ℂ)*E t =
      A⁻¹*((realBetaDensity g t:ℂ)*E t)-GammaLaplace.kernel (1/2) z t
    rw [normalizedBetaRemainder,ite_eq_left ht,← betaReference_kernel ht,ofReal_sub,ofReal_div]
    change _ = A⁻¹*((realBetaDensity g t:ℂ)*E t)-(betaReferenceDensity t:ℂ)*E t
    ring
  have iQ : Integrable Q μ := ((iS.const_mul A⁻¹).sub iG).congr qrep.symm
  have eqint : (∫ t, Q t ∂μ) = centeredBeta g z/A-GammaLaplace.transform (1/2) z := by
    rw [integral_congr_ae qrep,integral_sub (iS.const_mul A⁻¹) iG,integral_const_mul,Sp]
    change A⁻¹*centeredBeta g z-GammaLaplace.transform (1/2) z = _
    ring
  have uM : Measurable (normalizedBetaErrorSlope g) := by
    unfold normalizedBetaErrorSlope
    have e : Measurable (fun t : ℝ => 1/(2*t*Real.sqrt t)) := by fun_prop
    exact ((measurable_deriv _).div_const _).add e
  have iU : Integrable U μ :=
    V.mono' ((continuous_ofReal.measurable.comp uM).mul ce.measurable).aestronglyMeasurable bd
  have d (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt Q (U t-z*Q t) t := by
    have C : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have e : HasDerivAt E (E t*(-z)) t := by simpa only [E,mul_one] using (C.const_mul (-z)).cexp
    have D := (normalizedBetaRemainder_derivative g₀ ht).ofReal_comp.mul e
    change HasDerivAt Q _ t at D
    convert D using 1
    unfold U Q
    ring
  have iD : Integrable (fun t => U t-z*Q t) μ := iU.sub (iQ.const_mul z)
  have c₀ : ContinuousWithinAt Q (Ici 0) 0 :=
    (continuous_ofReal.continuousAt.comp_continuousWithinAt
      (normalizedBetaRemainder_continuousWithin_zero hg)).mul ce.continuousWithinAt
  have Q₀ : Q 0 = 0 := by simp [Q,normalizedBetaRemainder]
  have Qend : Tendsto Q atTop (𝓝 0) := by
    have h := (normalizedBetaRemainder_tendsto_atTop g₀).norm
    rw [norm_zero] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    unfold Q
    rw [norm_mul,norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (en t ht)
  have ibp := integral_Ioi_of_hasDerivAt_of_tendsto c₀ d iD Qend
  change (∫ t, U t-z*Q t ∂μ) = 0-Q 0 at ibp
  rw [integral_sub iU (iQ.const_mul z),integral_const_mul,Q₀,sub_zero] at ibp
  have equality : z*(∫ t, Q t ∂μ) = ∫ t, U t ∂μ := (sub_eq_zero.mp ibp).symm
  rw [← eqint,equality]
  exact norm_integral_le_of_norm_le V bd

end GLZ.WaveNodes
