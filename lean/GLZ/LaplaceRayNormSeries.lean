module

public import GLZ.LaplaceOpenRotation
public import GLZ.GammaRadialScale
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A common Laplace ray with a rate growing linearly in the mode index
has a summable series of integral norms. -/

@[expose] public section

namespace GLZ

open Complex Set MeasureTheory GLZ.GammaExpectation
open scoped ENNReal Topology

theorem rotatedIntegrand_norm_series {f : ℂ → ℂ} {C d : ℝ} {N : ℕ}
    (df : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 < z.re → ‖f z‖ ≤ C) (C₀ : 0 ≤ C)
    (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) (hd : 0 < d)
    (W : ℕ → ℂ) (hW : ∀ k : ℕ, d*((k:ℝ)+1) ≤ (W k*s).re) :
    (∀ k, IntegrableOn (rotatedIntegrand f N (W k) s) (Ioi 0)) ∧
      Summable (fun k => ∫ t in Ioi (0:ℝ), ‖rotatedIntegrand f N (W k) s t‖) := by
  let m := (N:ℝ)+1
  let D (k : ℕ) := d*((k:ℝ)+1)
  let F (k : ℕ) := rotatedIntegrand f N (W k) s
  let G (k : ℕ) (t : ℝ) := C*(t^N*Real.exp (-D k*t))
  have mp : 0 < m := by unfold m; positivity
  have dp (k : ℕ) : 0 < D k := by unfold D; positivity
  have gi (k : ℕ) : IntegrableOn (G k) (Ioi 0) := by
    simpa only [IntegrableOn,G,m,add_sub_cancel_right,Real.rpow_natCast] using
      (GammaLaplace.gamma_majorant mp (dp k)).const_mul C
  have p (t : ℝ) (ht : 0 < t) : 0 < (s*(t:ℂ)).re := by
    rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_pos hs ht
  have cf : ContinuousOn (fun t : ℝ => f (s*(t:ℂ))) (Ioi 0) :=
    fun t (ht : 0 < t) => (ContinuousAt.comp (f := fun v : ℝ => s*(v:ℂ))
      (df (p t ht)).continuousAt (by fun_prop)).continuousWithinAt
  have E (k : ℕ) (t : ℝ) (ht : 0 < t) : ‖F k t‖ ≤ G k t := by
    have e : ‖Complex.exp (-(W k*s)*(t:ℂ))‖ ≤ Real.exp (-D k*t) := by
      rw [Complex.norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (hW k)) ht.le
    unfold F rotatedIntegrand G
    rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left e (pow_nonneg ht.le _)) (bf (p t ht))
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have i (k : ℕ) : IntegrableOn (F k) (Ioi 0) := by
    have c : Continuous (fun t : ℝ => (t:ℂ)^N*Complex.exp (-(W k*s)*(t:ℂ))) := by fun_prop
    apply (gi k).mono' ((c.continuousOn.mul cf).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
    exact E k t ht
  have I (k : ℕ) : (∫ t in Ioi (0:ℝ), G k t) = C*radialMass N (D k) := by
    unfold G
    rw [integral_const_mul]
    have e := integral_radial_eq (dp k) N (fun _ => (1:ℝ))
    have y : (∫ u in Ioi (0:ℝ), density ((N:ℝ)+1) u) = 1 := integral_density mp
    simp only [mul_one] at e
    rw [e,y,mul_one]
  have b (k : ℕ) : (∫ t in Ioi (0:ℝ), ‖F k t‖) ≤
      (C*radialMass N d)*(1/((k:ℝ)+1)^(N+1)) := by
    apply (setIntegral_mono_on (i k).norm (gi k) measurableSet_Ioi (E k)).trans
    rw [I,radialMass,radialMass,show D k = d*((k:ℝ)+1) from rfl,mul_pow,
      div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    apply le_of_eq
    ring
  have s₀ : Summable (fun k : ℕ => 1/((k:ℝ)+1)^(N+1)) := by
    have Q := (Real.summable_one_div_nat_add_rpow 1 m).2 (by
      unfold m
      have h : (0:ℝ) < N := by exact_mod_cast hN
      linarith only [h])
    have a (k : ℕ) : |(k:ℝ)+1| = (k:ℝ)+1 := abs_of_nonneg (by positivity)
    have mN : m = ((N+1:ℕ):ℝ) := by simp [m]
    simpa only [a,mN,Real.rpow_natCast] using Q
  refine ⟨i,(s₀.mul_left (C*radialMass N d)).of_norm_bounded (fun k => ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact b k

theorem integrable_tsum_of_integral_norm_series {μ : Measure ℝ} {f : ℕ → ℝ → ℂ}
    (hf : ∀ k, Integrable (f k) μ) (hs : Summable (fun k => ∫ t, ‖f k t‖ ∂μ)) :
    Integrable (fun t => ∑' k, f k t) μ := by
  have e (k : ℕ) : (∫⁻ t, ‖f k t‖ₑ ∂μ) = ‖∫ t, ‖f k t‖ ∂μ‖ₑ :=
    (eNorm_integral_norm_eq_lintegral_eNorm (hf k)).symm
  have L : (∫⁻ t, ∑' k, ‖f k t‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hf k).aestronglyMeasurable.eNorm),funext e]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  have M : ∀ᵐ t ∂μ, ∑' k, ‖f k t‖ₑ < ∞ :=
    ae_lt_top' (AEMeasurable.tsum (fun k => (hf k).aestronglyMeasurable.eNorm)) L
  have A : AEStronglyMeasurable (fun t => ∑' k, f k t) μ := by
    apply aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n t => ∑ k ∈ Finset.range n, f k t)
    · intro n
      exact (integrable_finsetSum _ (fun k _ => hf k)).aestronglyMeasurable
    · filter_upwards [M] with t ht
      have s := tsum_eNorm_ne_top_iff_summable_norm.mp ht.ne
      exact (s.of_norm_bounded (fun _ => le_rfl)).tendsto_sum_tsum_nat
  refine ⟨A,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt (lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm)) L.lt_top

end GLZ
