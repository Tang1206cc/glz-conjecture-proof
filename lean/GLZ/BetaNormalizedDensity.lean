module

public import GLZ.BetaEvenSeries
public import GLZ.BetaLocalEnvelope
import Mathlib.Analysis.Calculus.MeanValue

/-! Removing the inverse-square-root singularity leaves a real
density that starts at one and has a small local Lipschitz bound. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def betaDensityLeading (g : ℝ) : ℝ :=
  (Real.sqrt (stationaryScale g)*Real.cos (stationaryAngle g))⁻¹

theorem betaDensityLeading_pos (g : ℝ) : 0 < betaDensityLeading g := by
  unfold betaDensityLeading
  exact inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le (stationaryScale_ge_one g)))
    (Real.cos_pos_of_mem_Ioo (stationaryAngle_spec g).1))

private noncomputable def realBetaEvenSeries (g t : ℝ) : ℝ :=
  (betaEvenSeries g (betaLocalSeriesArgument g t:ℂ)).re

noncomputable def normalizedBetaLocal (g t : ℝ) : ℝ :=
  betaLocalEnvelope t*(betaEvenSeries g (betaLocalSeriesArgument g t:ℂ)).re

private theorem realBetaEvenSeries_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    realBetaEvenSeries g 0 = 1 := by
  unfold realBetaEvenSeries
  rw [betaLocalSeriesArgument_zero,ofReal_zero]
  have h : (∑' n : ℕ, betaEvenCoefficient g n*(0:ℂ)^n) = 0 := by
    rw [tsum_eq_single 0]
    · simp only [betaEvenCoefficient,mul_zero,pow_zero,zero_add,zero_mul,mul_one,
        betaCauchy_coefficient_one hg]
    · intro n hn
      rw [zero_pow hn,mul_zero]
  rw [betaEvenSeries,h,add_zero,one_re]

private theorem realBetaEvenSeries_derivative {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 ≤ t) (hU : t ≤ 1/256) :
    DifferentiableAt ℝ (realBetaEvenSeries g) t ∧ |deriv (realBetaEvenSeries g) t| ≤ 2 := by
  let Y := betaLocalSeriesArgument g
  let Q := betaEvenSeries g
  let s := Real.exp (-t)/stationaryScale g
  obtain ⟨yp,yt,dy,sys⟩ := betaLocalSeriesArgument_bounds g ht
  have yy : ‖(Y t:ℂ)‖ ≤ 1/256 := by
    rw [norm_real,Real.norm_of_nonneg yp]
    exact yt.trans hU
  obtain ⟨dq,bq⟩ := betaEvenSeries_derivative_bound hg yy
  have dh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (dq.hasDerivAt.comp t dy.ofReal_comp)
  change HasDerivAt (realBetaEvenSeries g) ((deriv Q (Y t:ℂ))*(s:ℂ)).re t at dh
  refine ⟨dh.differentiableAt,?_⟩
  rw [dh.deriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) sys).trans bq

theorem normalizedBetaLocal_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    normalizedBetaLocal g 0 = 1 := by
  change betaLocalEnvelope 0*realBetaEvenSeries g 0 = 1
  rw [betaLocalEnvelope_zero,realBetaEvenSeries_zero hg,mul_one]

theorem normalizedBetaLocal_derivative {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 ≤ t) (hU : t ≤ 1/256) :
    DifferentiableAt ℝ (normalizedBetaLocal g) t ∧ |deriv (normalizedBetaLocal g) t| ≤ 13/5 := by
  let E := realBetaEvenSeries g
  let J := betaLocalEnvelope
  have EM (v : ℝ) := realBetaEvenSeries_derivative (t := v) hg
  have T := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := E)
    (fun _ (h : _ ∈ Icc (0:ℝ) (1/256)) => (EM _ h.1 h.2).1)
    (fun _ (h : _ ∈ Icc (0:ℝ) (1/256)) => by rw [Real.norm_eq_abs]; exact (EM _ h.1 h.2).2)
    (convex_Icc _ _) (left_mem_Icc.mpr (by norm_num)) (show t ∈ Icc 0 (1/256) from ⟨ht,hU⟩)
  rw [show E 0 = 1 from realBetaEvenSeries_zero hg,sub_zero,Real.norm_eq_abs,
    Real.norm_of_nonneg ht] at T
  have ET : |E t| ≤ 1+2*t := calc
    _ = |(E t-1)+1| := by rw [sub_add_cancel]
    _ ≤ |E t-1|+|(1:ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_one]; linarith
  obtain ⟨j₀,j₁,dj,bj⟩ := betaLocalEnvelope_bounds ht
  obtain ⟨de,be⟩ := EM t ht hU
  have d := dj.hasDerivAt.mul de.hasDerivAt
  change HasDerivAt (normalizedBetaLocal g) (deriv J t*E t+J t*deriv E t) t at d
  refine ⟨d.differentiableAt,?_⟩
  rw [d.deriv]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos j₀]
  have l := mul_le_mul bj ET (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
  have r := mul_le_mul j₁ be (abs_nonneg _) zero_le_one
  linarith only [l,r,hU]

theorem normalizedBetaLocal_sub_one {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 ≤ t) (hU : t ≤ 1/256) :
    |normalizedBetaLocal g t-1| ≤ (13/5)*t := by
  have D (v : ℝ) := normalizedBetaLocal_derivative (t := v) hg
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := normalizedBetaLocal g)
    (fun _ (h : _ ∈ Icc (0:ℝ) (1/256)) => (D _ h.1 h.2).1)
    (fun _ (h : _ ∈ Icc (0:ℝ) (1/256)) => by rw [Real.norm_eq_abs]; exact (D _ h.1 h.2).2)
    (convex_Icc _ _) (left_mem_Icc.mpr (by norm_num)) (show t ∈ Icc 0 (1/256) from ⟨ht,hU⟩)
  simpa only [normalizedBetaLocal_zero hg,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] using H

private theorem beta_density_normalization (g : ℝ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t*(2*betaLocalDensityScale g t))/betaDensityLeading g = betaLocalEnvelope t := by
  let M := stationaryScale g
  let c := Real.cos (stationaryAngle g)
  let a := 1-Real.exp (-t)
  have A : 0 < a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have B : 0 < M := zero_lt_one.trans_le (stationaryScale_ge_one g)
  have cp : 0 < c := Real.cos_pos_of_mem_Ioo (stationaryAngle_spec g).1
  have msq := Real.sq_sqrt B.le
  have mp := Real.sqrt_pos.mpr B
  have ap := Real.sqrt_pos.mpr A
  rw [betaLocalEnvelope_eq ht]
  change (Real.sqrt t*(2*(Real.exp (-t/2)/(2*M*Real.sqrt (a/M)*c))))/(Real.sqrt M*c)⁻¹ =
    Real.sqrt t*Real.exp (-t/2)/Real.sqrt a
  rw [Real.sqrt_div A.le]
  field_simp [B.ne',mp.ne',ap.ne',cp.ne']
  nlinarith only [msq]

theorem realBetaDensity_normalized {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (hU : t < 1/256) :
    Real.sqrt t*realBetaDensity g t/betaDensityLeading g = normalizedBetaLocal g t := by
  let p := betaLocalRadius g t
  obtain ⟨pp,pu⟩ := betaLocalRadius_bounds g ht hU.le
  have P : ‖(p:ℂ)‖ < 7/20 := by
    rw [norm_real,Real.norm_of_nonneg pp.le]
    exact pu.trans_lt (by norm_num)
  have y := (betaLocalSeriesArgument_bounds g ht.le).1
  have U : (p:ℂ)^2 = (betaLocalSeriesArgument g t:ℂ) := by
    rw [← ofReal_pow]
    exact congrArg Complex.ofReal (Real.sq_sqrt y)
  have h := realBetaDensity_localFormula hg ht hU
  dsimp only at h
  change (realBetaDensity g t:ℂ) = (betaLocalDensityScale g t:ℂ)*
    (deriv (betaInverseExponential g) (p:ℂ)+deriv (betaInverseExponential g) (-(p:ℂ))) at h
  rw [betaInverse_derivative_pair hg P,U] at h
  have f := congrArg Complex.re h
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num] at f
  change realBetaDensity g t = betaLocalDensityScale g t*(2*realBetaEvenSeries g t) at f
  change Real.sqrt t*realBetaDensity g t/betaDensityLeading g =
    betaLocalEnvelope t*realBetaEvenSeries g t
  rw [f,← beta_density_normalization g ht]
  ring

end GLZ.WaveNodes
