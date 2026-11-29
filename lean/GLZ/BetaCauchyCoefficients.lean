module

public import GLZ.BetaInverseExponential
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Cauchy's coefficient bound is uniform in the real Beta parameter
and applies at the radius used by the small-time density control. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Metric
open scoped ENNReal

noncomputable def betaCauchyRadius : NNReal := ⟨7/20,by norm_num⟩

noncomputable def betaInverseRemainder (g : ℝ) (p : ℂ) : ℂ := betaInverseExponential g p-p

noncomputable def betaCauchySeries (g : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  cauchyPowerSeries (betaInverseRemainder g) 0 (betaCauchyRadius:ℝ)

theorem betaCauchySeries_represents {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    HasFPowerSeriesOnBall (betaInverseRemainder g) (betaCauchySeries g) 0 betaCauchyRadius := by
  have D : DifferentiableOn ℂ (betaInverseRemainder g) (closedBall 0 (betaCauchyRadius:ℝ)) := by
    intro p hp
    have h : ‖p‖ ≤ (betaCauchyRadius:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hp
    have t : ‖p‖ < 3504/10000 := h.trans_lt (by change (7/20:ℝ) < 3504/10000; norm_num)
    exact ((betaInverseExponential_differentiableAt hg t).sub differentiableAt_id).differentiableWithinAt
  exact D.hasFPowerSeriesOnBall (show 0 < betaCauchyRadius by change (0:ℝ) < 7/20; norm_num)

theorem betaCauchy_coefficient_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) (n : ℕ) :
    ‖(betaCauchySeries g).coeff n‖ ≤ (205/1000:ℝ)*(20/7)^n := by
  let R : ℝ := betaCauchyRadius
  have R₀ : R = 7/20 := rfl
  have Rp : 0 < R := by rw [R₀]; norm_num
  let f (θ : ℝ) := ‖betaInverseRemainder g (circleMap 0 R θ)‖
  have F (θ : ℝ) : f θ ≤ 205/1000 := by
    apply norm_betaInverseExponential_sub hg
    rw [norm_circleMap_zero,abs_of_pos Rp,R₀]
    norm_num
  have H : ‖∫ θ in (0:ℝ)..2*Real.pi, f θ‖ ≤ (205/1000:ℝ)*(2*Real.pi) := by
    have D := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (C := 205/1000)
      (a := 0) (b := 2*Real.pi) (fun θ _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
        exact F θ)
    simpa only [sub_zero,abs_of_pos (show 0 < 2*Real.pi by positivity)] using D
  have B : (2*Real.pi)⁻¹*(∫ θ in (0:ℝ)..2*Real.pi, f θ) ≤ 205/1000 := calc
    _ ≤ (2*Real.pi)⁻¹*((205/1000)*(2*Real.pi)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.norm_eq_abs] at H
      exact (le_abs_self _).trans H
    _ = _ := by field_simp [Real.pi_ne_zero]
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  unfold betaCauchySeries
  have D := norm_cauchyPowerSeries_le (betaInverseRemainder g) 0 R n
  refine D.trans ?_
  change (2*Real.pi)⁻¹*(∫ θ in (0:ℝ)..2*Real.pi, f θ)*|R|⁻¹^n ≤ _
  rw [abs_of_pos Rp,R₀,show (7/20:ℝ)⁻¹ = 20/7 by norm_num]
  exact mul_le_mul_of_nonneg_right B (by positivity)

end GLZ.WaveNodes
