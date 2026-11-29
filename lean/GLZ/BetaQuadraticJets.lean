module

public import GLZ.BetaQuadraticBounds
import Mathlib.Analysis.Normed.Group.Bounded

/-! The first two derivatives of the analytic quadratic factor at its
stationary point, obtained by differentiating its compact integral. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

private theorem integral_cast_pow_unit (n : ℕ) :
    (∫ x in (0:ℝ)..1, (x:ℂ)^n) = (1:ℂ)/(n+1) := by
  simp only [← ofReal_pow,intervalIntegral.integral_ofReal,integral_pow,
    one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,ofReal_div,ofReal_one,ofReal_add,ofReal_natCast]

theorem betaQuadraticFactor_zero (g : ℝ) : betaQuadraticFactor g 0 = 1 := by
  unfold betaQuadraticFactor betaQuadraticKernel
  simp only [mul_zero,zero_mul,Complex.exp_zero,add_zero,mul_one]
  have v := integral_cast_pow_unit 1
  norm_num only [pow_one,Nat.cast_one] at v
  rw [v]
  norm_num

theorem betaQuadraticSlope_zero (g : ℝ) :
    betaQuadraticSlope g 0 = 2*((g:ℂ)+(stationarySkew g:ℂ))/3 := by
  unfold betaQuadraticSlope betaQuadraticKernelSlope
  simp only [mul_zero,zero_mul,Complex.exp_zero,add_zero,mul_one,ofReal_add]
  rw [intervalIntegral.integral_mul_const,integral_cast_pow_unit]
  norm_num
  ring

noncomputable def betaQuadraticKernelAcceleration (g : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  let a : ℂ := g
  let b : ℂ := stationarySkew g
  (x:ℂ)^3*Complex.exp (a*w*(x:ℂ))*(a^2+2*a*b+a^2*b*w*(x:ℂ))

private theorem betaQuadraticKernelSlope_deriv (g : ℝ) (x : ℝ) (w : ℂ) :
    HasDerivAt (fun u => betaQuadraticKernelSlope g u x) (betaQuadraticKernelAcceleration g w x) w := by
  let a : ℂ := g
  let b : ℂ := stationarySkew g
  have H := hasDerivAt_id w
  have D := ((((H.const_mul a).mul_const (x:ℂ)).cexp).const_mul ((x:ℂ)^2)).mul
    (((H.const_mul (a*b)).mul_const (x:ℂ)).const_add (a+b))
  convert D using 1
  · funext u
    simp only [betaQuadraticKernelSlope,ofReal_add,ofReal_mul,Pi.mul_apply,id_eq,a,b]
  · simp only [betaQuadraticKernelAcceleration,id_eq,a,b]
    ring

noncomputable def betaQuadraticAcceleration (g : ℝ) (w : ℂ) : ℂ :=
  2*(∫ x in (0:ℝ)..1, betaQuadraticKernelAcceleration g w x)

theorem betaQuadraticSlope_deriv (g : ℝ) (w : ℂ) :
    HasDerivAt (betaQuadraticSlope g) (betaQuadraticAcceleration g w) w := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let s := Metric.ball w 1
  let H (z : ℂ × ℝ) := betaQuadraticKernelAcceleration g z.1 z.2
  have cH : Continuous H := by unfold H betaQuadraticKernelAcceleration; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall w 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn cH.continuousOn
  have i (v : ℂ) : Integrable (betaQuadraticKernelSlope g v) μ :=
    (by unfold betaQuadraticKernelSlope; fun_prop : Continuous (betaQuadraticKernelSlope g v)).continuousOn.integrableOn_Icc
  have J : Integrable (fun _ : ℝ => C) μ :=
    continuous_const.continuousOn.integrableOn_Icc
  have B : ∀ᵐ x ∂μ, ∀ v ∈ s, ‖betaQuadraticKernelAcceleration g v x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc] with x hx v hv
    exact hC (v,x) ⟨Metric.ball_subset_closedBall hv,hx⟩
  have A : Continuous (betaQuadraticKernelAcceleration g w) := by
    unfold betaQuadraticKernelAcceleration
    fun_prop
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w zero_lt_one : s ∈ 𝓝 w)
    (Eventually.of_forall fun v => (i v).aestronglyMeasurable) (i w) A.aestronglyMeasurable B J
    (ae_of_all _ fun x v _ => betaQuadraticKernelSlope_deriv g x v)).2.const_mul (2:ℂ)
  unfold betaQuadraticSlope betaQuadraticAcceleration
  simpa only [intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc,μ] using D

theorem betaQuadraticAcceleration_zero (g : ℝ) :
    betaQuadraticAcceleration g 0 = (g:ℂ)^2/2+(g:ℂ)*(stationarySkew g:ℂ) := by
  unfold betaQuadraticAcceleration betaQuadraticKernelAcceleration
  simp only [mul_zero,zero_mul,Complex.exp_zero,add_zero,mul_one]
  rw [intervalIntegral.integral_mul_const,integral_cast_pow_unit]
  norm_num
  ring

end GLZ.WaveNodes
