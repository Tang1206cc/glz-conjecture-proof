module

public import GLZ.BetaLaplaceModel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The half-Gamma comparison extends to the imaginary axis, with
the same quantitative constant. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def betaLaplacePrincipal (z : ℂ) : ℂ :=
  z⁻¹^((1/2:ℝ):ℂ)*Complex.Gamma (1/2)

private theorem beta_shift_tendsto (z : ℂ) :
    Tendsto (fun r : ℝ => z+(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 z) := by
  have h := (tendsto_const_nhds (x := z)).add (continuous_ofReal.tendsto (0:ℝ))
  simpa only [ofReal_zero,add_zero] using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

private theorem centeredBeta_tendsto_shift {g : ℝ} (hg : |g| ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    Tendsto (fun r : ℝ => centeredBeta g (z+(r:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 (centeredBeta g z)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let L := 𝓝[>] (0:ℝ)
  let W (r : ℝ) := z+(r:ℂ)
  let F (w : ℂ) (t : ℝ) := (realBetaDensity g t:ℂ)*Complex.exp (-(t:ℂ)*w)
  have D (w : ℂ) (hw : 0 ≤ w.re) :
      Integrable (F w) μ ∧ centeredBeta g w = ∫ t, F w t ∂μ := centeredBeta_density hg hw
  have eW : ∀ᶠ r in L, 0 ≤ (W r).re := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
    simpa only [W,add_re,ofReal_re] using add_nonneg hz (show 0 ≤ r from hr.le)
  have aT : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have iD : Integrable (realBetaDensity g) μ := by
    apply (D 0 (by simp)).1.norm.congr
    filter_upwards [aT] with t ht
    simp only [F,mul_zero,Complex.exp_zero,mul_one,norm_real,Real.norm_eq_abs,
      abs_of_pos (realBetaDensity_pos hg ht)]
  have wlim : Tendsto W L (𝓝 z) := beta_shift_tendsto z
  have lim : Tendsto (fun r => ∫ t, F (W r) t ∂μ) L (𝓝 (∫ t, F z t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (realBetaDensity g) ?_ ?_ iD ?_
    · exact eW.mono fun r hr => (D (W r) hr).1.aestronglyMeasurable
    · filter_upwards [eW] with r hr
      filter_upwards [aT] with t ht
      simp only [F,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (realBetaDensity_pos hg ht)]
      apply mul_le_of_le_one_right (realBetaDensity_pos hg ht).le
      rw [Complex.norm_exp,Real.exp_le_one_iff,mul_re,neg_re,neg_im,ofReal_re,ofReal_im,
        neg_zero,zero_mul,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hr
    · exact ae_of_all μ fun t => (show Continuous (fun w => F w t) by unfold F; fun_prop)
        |>.continuousAt.tendsto.comp wlim
  rw [← (D z hz).2] at lim
  exact (tendsto_congr' (eW.mono fun r hr => (D (W r) hr).2)).mpr lim

theorem betaLaplace_model_bound_closed {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {z : ℂ} (hz : 0 ≤ z.re) (hz₀ : z ≠ 0)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0)) :
    ‖z*(centeredBeta g z/(betaDensityLeading g:ℂ)-betaLaplacePrincipal z)‖ ≤
      ∫ t in Ioi 0, |normalizedBetaErrorSlope g t| := by
  let W (r : ℝ) := z+(r:ℂ)
  let L := 𝓝[>] (0:ℝ)
  let A : ℂ := betaDensityLeading g
  have h₀ : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith only [hg.2]
  have wlim : Tendsto W L (𝓝 z) := beta_shift_tendsto z
  have zwi : 0 ≤ z⁻¹.re := by rw [inv_re]; exact div_nonneg hz (normSq_nonneg _)
  have hc : ContinuousAt (fun w : ℂ => w ^ ((1/2:ℝ):ℂ)) z⁻¹ :=
    continuousAt_cpow_const_of_re_pos (Or.inl zwi) (by norm_num)
  have clim : Tendsto (fun r => betaLaplacePrincipal (W r)) L (𝓝 (betaLaplacePrincipal z)) :=
    (hc.tendsto.comp (wlim.inv₀ hz₀)).mul_const _
  have flim : Tendsto (fun r => ‖W r*(centeredBeta g (W r)/A-betaLaplacePrincipal (W r))‖)
      L (𝓝 ‖z*(centeredBeta g z/A-betaLaplacePrincipal z)‖) :=
    (wlim.mul (((centeredBeta_tendsto_shift h₀ hz).div_const A).sub clim)).norm
  apply le_of_tendsto flim
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
  have wr : 0 < (W r).re := by
    simpa only [W,add_re,ofReal_re] using add_pos_of_nonneg_of_pos hz (show 0 < r from hr)
  have b := betaLaplace_model_bound hg wr V
  rw [GammaLaplace.transform_eq (by norm_num : (0:ℝ) < 1/2) wr] at b
  convert b using 2 <;> simp only [betaLaplacePrincipal] <;> push_cast <;> rfl

theorem norm_betaLaplace_parameter_mul {z : ℂ} (hz : z ≠ 0) :
    ‖z*betaLaplacePrincipal z‖ = Real.sqrt Real.pi*Real.sqrt ‖z‖ := by
  have qp : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
  rw [betaLaplacePrincipal,Complex.Gamma_one_half_eq,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    norm_mul,norm_mul,norm_cpow_real,norm_cpow_real,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    norm_inv,Real.sqrt_inv,norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have h : ‖z‖*(Real.sqrt ‖z‖)⁻¹ = Real.sqrt ‖z‖ := by
    rw [← div_eq_mul_inv,div_eq_iff qp.ne']
    exact (Real.mul_self_sqrt (norm_nonneg z)).symm
  rw [← mul_assoc,h,mul_comm]

theorem betaLaplace_relative_error {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {z : ℂ} (hz : 0 ≤ z.re) (hz₀ : z ≠ 0)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0)) :
    ‖centeredBeta g z/((betaDensityLeading g:ℂ)*betaLaplacePrincipal z)-1‖ ≤
      (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|)/(Real.sqrt Real.pi*Real.sqrt ‖z‖) := by
  have A : (betaDensityLeading g:ℂ) ≠ 0 := ofReal_ne_zero.mpr (betaDensityLeading_pos g).ne'
  have D : 0 < Real.sqrt Real.pi*Real.sqrt ‖z‖ :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz₀))
  have B : betaLaplacePrincipal z ≠ 0 := by
    intro h
    have E := norm_betaLaplace_parameter_mul hz₀
    rw [h,mul_zero,norm_zero] at E
    exact D.ne' E.symm
  have E : centeredBeta g z/((betaDensityLeading g:ℂ)*betaLaplacePrincipal z)-1 =
      z*(centeredBeta g z/(betaDensityLeading g:ℂ)-betaLaplacePrincipal z)/
        (z*betaLaplacePrincipal z) := by
    field_simp
  rw [E,norm_div,norm_betaLaplace_parameter_mul hz₀]
  exact (div_le_div_iff_of_pos_right D).mpr (betaLaplace_model_bound_closed hg hz hz₀ V)

end GLZ.WaveNodes
