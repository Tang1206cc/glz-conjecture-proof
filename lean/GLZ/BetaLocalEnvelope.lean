module

public import GLZ.BetaLocalDensityFormula
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The elementary normalization of the stationary density extends
smoothly through zero and has a uniform derivative bound. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def unitExponentialAverage (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, Real.exp (t*x)

noncomputable def unitExponentialAverageSlope (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, x*Real.exp (t*x)

private theorem unitExponentialAverage_deriv (t : ℝ) :
    HasDerivAt unitExponentialAverage (unitExponentialAverageSlope t) t := by
  let S := ball t 1
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let C := Real.exp (|t|+1)
  have i (v : ℝ) : Integrable (fun x => Real.exp (v*x)) μ :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (v*x))).continuousOn.integrableOn_Icc
  have A : Continuous (fun x : ℝ => x*Real.exp (t*x)) := by fun_prop
  have J : Integrable (fun _ : ℝ => C) μ := continuous_const.continuousOn.integrableOn_Icc
  have B : ∀ᵐ x ∂μ, ∀ v ∈ S, ‖x*Real.exp (v*x)‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc] with x hx v hv
    have h : v-t < 1 := (abs_lt.mp (by simpa only [S,mem_ball,Real.dist_eq] using hv)).2
    have k : v ≤ |t|+1 := by linarith only [h,le_abs_self t]
    have r : v*x ≤ |t|+1 :=
      (mul_le_mul_of_nonneg_right k hx.1).trans (mul_le_of_le_one_right (by positivity) hx.2)
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hx.2).trans (Real.exp_le_exp.mpr r)
  have D (x v : ℝ) : HasDerivAt (fun w => Real.exp (w*x)) (x*Real.exp (v*x)) v := by
    have D := ((hasDerivAt_id v).mul_const x).exp
    change HasDerivAt (fun w : ℝ => Real.exp (w*x)) _ v at D
    simpa only [id_eq,mul_one,one_mul,mul_comm (Real.exp (v*x)) x] using D
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds t zero_lt_one : S ∈ 𝓝 t)
    (Eventually.of_forall fun v => (i v).aestronglyMeasurable) (i t) A.aestronglyMeasurable B J
    (ae_of_all _ fun x v _ => D x v)).2
  unfold unitExponentialAverage unitExponentialAverageSlope
  simpa only [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc,μ] using H

private theorem unitExponentialAverage_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ unitExponentialAverage t := by
  have e : Continuous (fun x : ℝ => Real.exp (t*x)) := by fun_prop
  have H := intervalIntegral.integral_mono_on zero_le_one
    (continuous_const.intervalIntegrable 0 1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1)
    (e.intervalIntegrable 0 1) (fun x hx => Real.one_le_exp_iff.mpr (mul_nonneg ht hx.1))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul,unitExponentialAverage] using H

private theorem unitExponentialAverageSlope_bounds (t : ℝ) :
    0 ≤ unitExponentialAverageSlope t ∧ unitExponentialAverageSlope t ≤ unitExponentialAverage t := by
  unfold unitExponentialAverageSlope unitExponentialAverage
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun x hx => mul_nonneg hx.1 (Real.exp_pos _).le),?_⟩
  have p : Continuous (fun x : ℝ => x*Real.exp (t*x)) := by fun_prop
  have q : Continuous (fun x : ℝ => Real.exp (t*x)) := by fun_prop
  exact intervalIntegral.integral_mono_on zero_le_one (p.intervalIntegrable 0 1) (q.intervalIntegrable 0 1)
    (fun x hx => mul_le_of_le_one_left (Real.exp_pos _).le hx.2)

private theorem unitExponentialAverage_eq {t : ℝ} (ht : t ≠ 0) :
    unitExponentialAverage t = (Real.exp t-1)/t := by
  let H (x : ℝ) := Real.exp (t*x)/t
  have d (x : ℝ) : HasDerivAt H (Real.exp (t*x)) x := by
    have p := (((hasDerivAt_id x).const_mul t).exp).div_const t
    simpa only [H,id_eq,mul_one,mul_div_cancel_right₀ _ ht] using p
  have q : Continuous (fun x : ℝ => Real.exp (t*x)) := by fun_prop
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (q.intervalIntegrable 0 1)
  simpa only [unitExponentialAverage,H,mul_one,mul_zero,Real.exp_zero,sub_div] using eq

noncomputable def betaLocalEnvelope (t : ℝ) : ℝ :=
  (Real.sqrt (unitExponentialAverage t))⁻¹

theorem betaLocalEnvelope_zero : betaLocalEnvelope 0 = 1 := by
  simp [betaLocalEnvelope,unitExponentialAverage]

theorem betaLocalEnvelope_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < betaLocalEnvelope t ∧ betaLocalEnvelope t ≤ 1 ∧
    DifferentiableAt ℝ betaLocalEnvelope t ∧ |deriv betaLocalEnvelope t| ≤ 1/2 := by
  let H := unitExponentialAverage t
  let S := unitExponentialAverageSlope t
  have h₁ : 1 ≤ H := unitExponentialAverage_ge_one ht
  have hp : 0 < H := zero_lt_one.trans_le h₁
  have sp : 0 < Real.sqrt H := Real.sqrt_pos.mpr hp
  have s₁ : 1 ≤ Real.sqrt H := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h₁
  have bound : 0 ≤ S ∧ S ≤ H := unitExponentialAverageSlope_bounds t
  have D := ((unitExponentialAverage_deriv t).sqrt hp.ne').inv sp.ne'
  change HasDerivAt betaLocalEnvelope _ t at D
  refine ⟨inv_pos.mpr sp,inv_le_one_of_one_le₀ s₁,D.differentiableAt,?_⟩
  rw [D.deriv]
  change |-(S/(2*Real.sqrt H))/(Real.sqrt H)^2| ≤ 1/2
  rw [Real.sq_sqrt hp.le,abs_div,abs_neg,abs_of_pos hp,
    abs_of_nonneg (div_nonneg bound.1 (by positivity))]
  rw [div_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt H*H)).mpr
  have Q := mul_le_mul_of_nonneg_right s₁ hp.le
  linarith only [Q,bound.2]

theorem betaLocalEnvelope_eq {t : ℝ} (ht : 0 < t) :
    betaLocalEnvelope t = Real.sqrt t*Real.exp (-t/2)/Real.sqrt (1-Real.exp (-t)) := by
  have hp : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have eq : Real.exp t-1 = Real.exp t*(1-Real.exp (-t)) := by
    rw [mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have s : Real.sqrt (Real.exp t) = Real.exp (t/2) := by
    rw [show Real.exp t = (Real.exp (t/2))^2 by rw [pow_two,← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos _)]
  unfold betaLocalEnvelope
  rw [unitExponentialAverage_eq ht.ne',eq,Real.sqrt_div (by positivity),Real.sqrt_mul (Real.exp_pos _).le,s,
    show -t/2 = -(t/2) by ring,Real.exp_neg]
  field_simp [(Real.sqrt_pos.mpr hp).ne',(Real.sqrt_pos.mpr ht).ne']
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

noncomputable def betaLocalSeriesArgument (g t : ℝ) : ℝ :=
  (1-Real.exp (-t))/stationaryScale g

theorem betaLocalSeriesArgument_zero (g : ℝ) : betaLocalSeriesArgument g 0 = 0 := by
  simp [betaLocalSeriesArgument]

theorem betaLocalSeriesArgument_bounds (g : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ betaLocalSeriesArgument g t ∧ betaLocalSeriesArgument g t ≤ t ∧
    HasDerivAt (betaLocalSeriesArgument g) (Real.exp (-t)/stationaryScale g) t ∧
    |Real.exp (-t)/stationaryScale g| ≤ 1 := by
  have E := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have M := stationaryScale_ge_one g
  have H := (((hasDerivAt_id t).neg.exp).const_sub 1).div_const (stationaryScale g)
  refine ⟨div_nonneg (sub_nonneg.mpr E) (by linarith),?_,?_,?_⟩
  · unfold betaLocalSeriesArgument
    have h := Real.add_one_le_exp (-t)
    exact (div_le_self (sub_nonneg.mpr E) M).trans (by linarith only [h])
  · change HasDerivAt (fun v : ℝ => (1-Real.exp (-v))/stationaryScale g) _ t
    simpa only [Pi.neg_apply,id_eq,neg_one_mul,mul_neg,mul_one,neg_neg] using H
  · rw [abs_of_pos (div_pos (Real.exp_pos _) (zero_lt_one.trans_le M))]
    exact (div_le_self (Real.exp_pos _).le M).trans E

end GLZ.WaveNodes
