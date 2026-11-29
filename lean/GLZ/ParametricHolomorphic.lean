module

public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! A parameter-dependent integral is holomorphic when its integrand
is holomorphic and uniformly dominated on a slightly larger disk.
Cauchy's estimate controls the derivative without differentiating the
special-function factors explicitly. -/

@[expose] public section

namespace GLZ

open Set Filter MeasureTheory Metric Complex
open scoped Topology

private theorem small_step_limit (δ : ℝ) (hp : 0 < δ) :
    Tendsto (fun n : ℕ => (δ:ℂ)/((n:ℂ)+1)) atTop (𝓝[≠] (0:ℂ)) := by
  have hn (n : ℕ) : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have lim := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, mul_zero, div_eq_mul_inv]
      using lim.const_mul (δ:ℂ)
  · exact Eventually.of_forall fun n => mem_compl_singleton_iff.mpr
      (div_ne_zero (ofReal_ne_zero.mpr hp.ne') (hn n))

theorem differentiableAt_integral_of_dominated_holomorphic
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℂ → X → ℂ}
    {z : ℂ} {δ : ℝ} (hp : 0 < δ) {B : X → ℝ}
    (hmeas : ∀ w ∈ ball z (2*δ), AEStronglyMeasurable (F w) μ)
    (hF : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun w => F w a) (ball z (2*δ)))
    (hB : ∀ᵐ a ∂μ, ∀ w ∈ ball z (2*δ), ‖F w a‖ ≤ B a)
    (hBi : Integrable B μ) :
    DifferentiableAt ℂ (fun w => ∫ a, F w a ∂μ) z := by
  let U := ball z (2*δ)
  let V := ball z δ
  have zU : z ∈ U := mem_ball_self (by positivity)
  have zV : z ∈ V := mem_ball_self hp
  let D (w : ℂ) (a : X) := deriv (fun u => F u a) w
  have intF : Integrable (F z) μ := hBi.mono' (hmeas z zU)
    (hB.mono fun _ h => h z zU)
  have dmeas : AEStronglyMeasurable (D z) μ := by
    let e (n : ℕ) := (δ:ℂ)/((n:ℂ)+1)
    have eu (n : ℕ) : z+e n ∈ U := by
      have hn : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have d : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
        rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      have q : ‖e n‖ ≤ δ := by
        dsimp only [e]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, d]
        exact div_le_self hp.le hn
      change dist (z+e n) z < 2*δ
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => (e n)⁻¹*(F (z+e n) a-F z a))
      (fun n => (aestronglyMeasurable_const).mul ((hmeas _ (eu n)).sub (hmeas _ zU))) ?_
    filter_upwards [hF] with a ha
    have hda := (ha.differentiableAt (isOpen_ball.mem_nhds zU)).hasDerivAt
    have h := hda.tendsto_slope_zero.comp (small_step_limit δ hp)
    simpa only [Function.comp_def, e, D, smul_eq_mul, slope, add_sub_cancel_left] using h
  have derivative_bound : ∀ᵐ a ∂μ, ∀ w ∈ V, ‖D w a‖ ≤ B a/δ := by
    filter_upwards [hF,hB] with a ha hb w hw
    have incl : closedBall w δ ⊆ U := by
      intro u hu
      change dist u z < 2*δ
      calc
        _ ≤ dist u w+dist w z := dist_triangle _ _ _
        _ < δ+δ := add_lt_add_of_le_of_lt (mem_closedBall.mp hu) (mem_ball.mp hw)
        _ = _ := by ring
    have e := Complex.cderiv_eq_deriv isOpen_ball ha hp incl
    change ‖deriv (fun u => F u a) w‖ ≤ B a/δ
    rw [← e]
    exact norm_cderiv_le hp fun u hu => hb u (incl (sphere_subset_closedBall hu))
  have derivative : ∀ᵐ a ∂μ, ∀ w ∈ V, HasDerivAt (fun u => F u a) (D w a) w := by
    filter_upwards [hF] with a ha w hw
    have wU : w ∈ U := (ball_subset_ball (by linarith)) hw
    exact (ha.differentiableAt (isOpen_ball.mem_nhds wU)).hasDerivAt
  have nU : ∀ᶠ w in 𝓝 z, w ∈ U := isOpen_ball.mem_nhds zU
  have nmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    nU.mono (fun _ hw => hmeas _ hw)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds zV)
    nmeas intF dmeas derivative_bound (hBi.div_const δ) derivative).2.differentiableAt

end GLZ
