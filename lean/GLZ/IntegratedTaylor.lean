module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A fixed Cauchy circle gives a common geometric majorant for the Taylor
series of a parameter-dependent integral. -/

@[expose] public section

namespace GLZ

open Complex Filter MeasureTheory Metric Set FormalMultilinearSeries
open scoped Topology

noncomputable def taylorCoeffZero (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0/(n.factorial:ℂ)

theorem norm_taylorCoeffZero_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R B : ℝ} (hR : 0 < R)
    (hB : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ B) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ B/R^n := by
  have h : DiffContOnCl ℂ f (ball (0:ℂ) R) :=
    ⟨hf.differentiableOn,hf.continuous.continuousOn⟩
  have b := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR h hB
  rw [taylorCoeffZero,norm_div,norm_natCast]
  calc
    _ ≤ ((n.factorial:ℝ)*B/R^n)/(n.factorial:ℝ) :=
      div_le_div_of_nonneg_right b (by positivity)
    _ = _ := by field_simp [show (n.factorial:ℝ) ≠ 0 by positivity]

private theorem small_increment_limit :
    Tendsto (fun n : ℕ => ((n:ℂ)+1)⁻¹) atTop (𝓝[≠] (0:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_add_atTop_nat 1)
  · exact Eventually.of_forall fun n => mem_compl_singleton_iff.mpr
      (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))

private theorem derivative_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} (hF : ∀ᵐ x ∂μ, Differentiable ℂ (fun z => F z x))
    (h : ∀ z, AEStronglyMeasurable (F z) μ) (z : ℂ) :
    AEStronglyMeasurable (fun x => deriv (fun w => F w x) z) μ := by
  let e (n : ℕ) : ℂ := ((n:ℂ)+1)⁻¹
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => (e n)⁻¹*(F (z+e n) x-F z x))
    (fun n => aestronglyMeasurable_const.mul ((h _).sub (h _))) ?_
  filter_upwards [hF] with x hx
  have lim := (hx z).hasDerivAt.tendsto_slope_zero.comp small_increment_limit
  simpa only [Function.comp_def,e,smul_eq_mul,slope,add_sub_cancel_left] using lim

theorem taylorCoeffZero_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} (hF : ∀ᵐ x ∂μ, Differentiable ℂ (fun z => F z x))
    (h : ∀ z, AEStronglyMeasurable (F z) μ) (n : ℕ) :
    AEStronglyMeasurable (fun x => taylorCoeffZero (fun z => F z x) n) μ := by
  have A (j : ℕ) (z : ℂ) :
      AEStronglyMeasurable (fun x => iteratedDeriv j (fun w => F w x) z) μ := by
    induction j generalizing z with
    | zero => simpa only [iteratedDeriv_zero] using h z
    | succ j ih =>
      simp only [iteratedDeriv_succ]
      apply derivative_measurable (F := fun w x => iteratedDeriv j (fun v => F v x) w) _ ih
      filter_upwards [hF] with x hx
      exact (hx.contDiff : ContDiff ℂ ⊤ (fun w => F w x)).differentiable_iteratedDeriv j (by simp)
  simpa only [taylorCoeffZero,div_eq_mul_inv] using (A n 0).mul_const ((n.factorial:ℂ)⁻¹)

theorem taylorCoeffZero_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => z^n*taylorCoeffZero f n) (f z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hf (0:ℂ) z
  simpa only [sub_zero,smul_eq_mul,taylorCoeffZero,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

/-- Taylor coefficients of an integral of entire functions. A single
integrable majorant on the Cauchy circle provides the exchange. -/
theorem integrated_taylor_series {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℂ → X → ℂ} (hF : ∀ᵐ x ∂μ, Differentiable ℂ (fun z => F z x))
    (h : ∀ z, AEStronglyMeasurable (F z) μ) {R : ℝ} (hR : 0 < R)
    {B : X → ℝ} (hB : ∀ᵐ x ∂μ, ∀ z ∈ sphere (0:ℂ) R, ‖F z x‖ ≤ B x)
    (intB : Integrable B μ) :
    HasFPowerSeriesAt (fun z => ∫ x, F z x ∂μ)
      (ofScalars ℂ (fun n => ∫ x, taylorCoeffZero (fun z => F z x) n ∂μ)) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  have evt : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball (0:ℂ) (R/2) := ball_mem_nhds _ (by linarith)
  filter_upwards [evt] with z hz
  have Z : ‖z‖/R ≤ 1/2 := by
    apply (div_le_iff₀ hR).mpr
    have zz : ‖z‖ < R/2 := by simpa only [mem_ball,dist_zero_right] using hz
    linarith
  let c (n : ℕ) (x : X) := taylorCoeffZero (fun z => F z x) n
  let g (n : ℕ) (x : X) := B x*(1/2:ℝ)^n
  have s (x : X) : HasSum (fun n => g n x) (B x*((1-(1/2:ℝ))⁻¹)) :=
    (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (B x)
  have upper (n : ℕ) : ∀ᵐ x ∂μ, ‖z^n*c n x‖ ≤ g n x := by
    filter_upwards [hF,hB] with x d b
    have radius : ‖(R:ℂ)‖ = R := by rw [norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have bp : 0 ≤ B x := (norm_nonneg _).trans (b (R:ℂ) (by rw [mem_sphere,dist_zero_right,radius]))
    have e := norm_taylorCoeffZero_le d hR b n
    change ‖z^n*c n x‖ ≤ B x*(1/2:ℝ)^n
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖z‖^n*(B x/R^n) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = B x*(‖z‖/R)^n := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) Z n) bp
  have gi : Integrable (fun x => ∑' n, g n x) μ :=
    (intB.mul_const _).congr (ae_of_all _ fun x => (s x).tsum_eq.symm)
  have H := hasSum_integral_of_dominated_convergence (μ := μ) (f := F z)
    (F := fun n x => z^n*c n x) g
    (fun n => (taylorCoeffZero_measurable hF h n).const_mul _) upper
    (ae_of_all _ fun x => (s x).summable) gi (hF.mono fun x dx => taylorCoeffZero_hasSum dx z)
  simp_rw [integral_const_mul] at H
  simpa only [coeff_ofScalars,zero_add,smul_eq_mul,c] using H

end GLZ
