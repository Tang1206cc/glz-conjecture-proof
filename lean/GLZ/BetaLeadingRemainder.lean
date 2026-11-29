module

public import GLZ.BetaDensityTail
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Removing the leading stationary density leaves zero boundary
values at time zero and at infinity. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter
open scoped Topology

noncomputable def betaReferenceDensity (t : ℝ) : ℝ := (Real.sqrt t)⁻¹

noncomputable def normalizedBetaRemainder (g t : ℝ) : ℝ :=
  if 0 < t then realBetaDensity g t/betaDensityLeading g-betaReferenceDensity t else 0

private theorem betaReferenceDensity_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt betaReferenceDensity (-(1/(2*t*Real.sqrt t))) t := by
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have R := (Real.hasDerivAt_sqrt ht.ne').inv hp.ne'
  change HasDerivAt betaReferenceDensity _ t at R
  convert R using 1
  rw [Real.sq_sqrt ht.le]
  ring

theorem normalizedBetaRemainder_derivative {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    HasDerivAt (normalizedBetaRemainder g) (normalizedBetaErrorSlope g t) t := by
  have D := ((realBetaDensity_derivative hg ht).differentiableAt.hasDerivAt.div_const
    (betaDensityLeading g)).sub (betaReferenceDensity_deriv ht)
  rw [sub_neg_eq_add] at D
  apply D.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu
  simp only [normalizedBetaRemainder,ite_eq_left hu,Pi.sub_apply]

private theorem normalizedBetaRemainder_small {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (hu : t < 1/256) :
    |normalizedBetaRemainder g t| ≤ (13/5)*Real.sqrt t := by
  have H := realBetaDensity_normalized hg ht hu
  have hp := Real.sqrt_pos.mpr ht
  have W : realBetaDensity g t/betaDensityLeading g = normalizedBetaLocal g t/Real.sqrt t := by
    apply (eq_div_iff hp.ne').mpr
    calc
      _ = Real.sqrt t*realBetaDensity g t/betaDensityLeading g := by ring
      _ = _ := H
  rw [normalizedBetaRemainder,ite_eq_left ht,W,betaReferenceDensity,← one_div,← sub_div,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have B := normalizedBetaLocal_sub_one hg ht.le hu.le
  nlinarith only [B,Real.sq_sqrt ht.le]

theorem normalizedBetaRemainder_continuousWithin_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    ContinuousWithinAt (normalizedBetaRemainder g) (Ici 0) 0 := by
  have K : Tendsto (fun t : ℝ => (13/5:ℝ)*Real.sqrt t) (𝓝[Ici 0] 0) (𝓝 0) := by
    have A := Real.continuous_sqrt.continuousAt (x := (0:ℝ))
    have b : Tendsto Real.sqrt (𝓝[Ici (0:ℝ)] 0) (𝓝 (Real.sqrt 0)) :=
      A.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.sqrt_zero,mul_zero] using b.const_mul (13/5:ℝ)
  have ev : ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, ‖normalizedBetaRemainder g t‖ ≤ (13/5)*Real.sqrt t := by
    have p : (0:ℝ) < 1/256 := by norm_num
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ici 0),
      (eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds] with t ht hU
    rw [Real.norm_eq_abs]
    rcases lt_or_eq_of_le ht with h | h
    · exact normalizedBetaRemainder_small hg h hU
    · simp [← h,normalizedBetaRemainder]
  have T := squeeze_zero_norm' ev K
  simpa only [ContinuousWithinAt,normalizedBetaRemainder,lt_irrefl,ite_false] using T

theorem normalizedBetaRemainder_tendsto_atTop {g : ℝ} (hg : |g| ≤ 1) :
    Tendsto (normalizedBetaRemainder g) atTop (𝓝 0) := by
  have A := (realBetaDensity_tail hg (show (0:ℝ) < 1 by norm_num)).1
  have B : Tendsto betaReferenceDensity atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h := (A.div_const (betaDensityLeading g)).sub B
  rw [zero_div,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [normalizedBetaRemainder,ite_eq_left ht]

end GLZ.WaveNodes
