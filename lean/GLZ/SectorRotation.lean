module

public import GLZ.LaplaceRotation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positive change of scale determines a Laplace integral throughout an
open convex cone and on its convergent boundary rays. -/

@[expose] public section

namespace GLZ

open Complex Filter MeasureTheory Metric Set
open scoped Topology

private theorem integrable_sectorEnvelope (n : ℕ) (C D : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => C*((t^n)*Real.exp (-r*t)+D*(t^(n-2)*Real.exp (-r*t)))) (Ioi 0) := by
  have E (k : ℕ) : IntegrableOn (fun t : ℝ => t^k*Real.exp (-r*t)) (Ioi 0) := by
    change Integrable (fun t : ℝ => t^k*Real.exp (-r*t)) (volume.restrict (Ioi 0))
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      GammaLaplace.gamma_majorant (m := (k:ℝ)+1) (by positivity) hr
  exact ((E n).add ((E (n-2)).const_mul D)).const_mul C

private theorem norm_rotatedIntegrand_sector {f : ℂ → ℂ} {C d r : ℝ}
    (hC : 0 ≤ C) (hd : 0 < d) {n : ℕ} (hn : 2 ≤ n) {w z : ℂ}
    (hz : d ≤ ‖z‖) (hr : r ≤ (w*z).re) {t : ℝ} (ht : 0 < t)
    (hf : ‖f (z*(t:ℂ))‖ ≤ C*(1+‖z*(t:ℂ)‖⁻¹^2)) :
    ‖rotatedIntegrand f n w z t‖ ≤ C*(t^n*Real.exp (-r*t)+d⁻¹^2*(t^(n-2)*Real.exp (-r*t))) := by
  have E : Real.exp (-((w*z).re*t)) ≤ Real.exp (-r*t) := by
    rw [← neg_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) ht.le)
  have h := (inv_anti₀ (mul_pos hd ht) (mul_le_mul_of_nonneg_right hz ht.le))
  rw [norm_mul,norm_real,Real.norm_of_nonneg ht.le] at hf
  have D : ‖f (z*(t:ℂ))‖ ≤ C*(1+(d*t)⁻¹^2) :=
    hf.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (hd.le.trans hz) ht.le)) h 2) 1) hC)
  have H : t^n*(t⁻¹)^2 = t^(n-2) := by
    nth_rw 1 [show n = n-2+2 by omega]
    rw [pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),mul_one]
  unfold rotatedIntegrand
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le,norm_exp,neg_mul,neg_re,
    mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left E (pow_nonneg ht.le n)) D (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_inv,mul_pow]
  linear_combination C*d⁻¹^2*Real.exp (-r*t)*H

theorem rotatedIntegrand_integrable_on_ray {f : ℂ → ℂ} {z w : ℂ} (zn : z ≠ 0)
    (c : ContinuousOn (fun t : ℝ => f (z*(t:ℂ))) (Ioi 0))
    {C : ℝ} (hC : 0 ≤ C) (bf : ∀ t : ℝ, 0 < t → ‖f (z*(t:ℂ))‖ ≤ C*(1+‖z*(t:ℂ)‖⁻¹^2))
    {n : ℕ} (hn : 2 ≤ n) (hw : 0 < (w*z).re) :
    IntegrableOn (rotatedIntegrand f n w z) (Ioi 0) := by
  have m : AEStronglyMeasurable (rotatedIntegrand f n w z) (volume.restrict (Ioi 0)) := by
    unfold rotatedIntegrand
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (c.aestronglyMeasurable measurableSet_Ioi)
  apply (integrable_sectorEnvelope n C ((‖z‖⁻¹)^2) hw).mono' m
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact norm_rotatedIntegrand_sector hC (norm_pos_iff.mpr zn) hn le_rfl le_rfl ht (bf t ht)

theorem rotatedLaplace_eq_on_sector {U : Set ℂ} (oU : IsOpen U) (cU : Convex ℝ U)
    (sU : ∀ {z : ℂ}, z ∈ U → ∀ {t : ℝ}, 0 < t → z*(t:ℂ) ∈ U)
    {f : ℂ → ℂ} (df : DifferentiableOn ℂ f U) (cf : ContinuousOn f (closure U \ {0}))
    {C : ℝ} (hC : 0 ≤ C) (bf : ∀ z ∈ closure U \ {0}, ‖f z‖ ≤ C*(1+‖z‖⁻¹^2))
    {n : ℕ} (hn : 2 ≤ n) {w : ℂ} (wU : ∀ z ∈ U, 0 < (w*z).re)
    {z₀ z : ℂ} (h₀ : z₀ ∈ U) (hz : z ∈ closure U) (wz : 0 < (w*z).re) :
    rotatedLaplace f n w z = rotatedLaplace f n w z₀ := by
  let g := rotatedIntegrand f n w
  let μ := volume.restrict (Ioi (0:ℝ))
  have win : ∀ y ∈ U, y ≠ 0 := by
    intro y hy e
    have h := wU y hy
    rw [e,mul_zero,zero_re] at h
    exact (lt_irrefl _) h
  have zne : z ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_re] at wz
    exact (lt_irrefl _) wz
  have sC {y : ℂ} (hy : y ∈ closure U \ {0}) {t : ℝ} (ht : 0 < t) :
      y*(t:ℂ) ∈ closure U \ {0} := by
    have M : MapsTo (fun v : ℂ => v*(t:ℂ)) U U := fun _ hv => sU hv ht
    exact ⟨M.closure (by fun_prop) hy.1,
      mul_ne_zero (fun e => hy.2 (mem_singleton_iff.mpr e)) (ofReal_ne_zero.mpr ht.ne')⟩
  have mG {y : ℂ} (hy : y ∈ closure U \ {0}) : AEStronglyMeasurable (g y) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t (ht : 0 < t)
    have M : MapsTo (fun v : ℝ => y*(v:ℂ)) (Ioi 0) (closure U \ {0}) :=
      fun _ hv => sC hy hv
    exact (ContinuousAt.continuousWithinAt (by fun_prop :
      ContinuousAt (fun v : ℝ => (v:ℂ)^n*Complex.exp (-(w*y)*(v:ℂ))) t)).mul
      ((cf.comp (by fun_prop) M) t ht)
  have bG {y : ℂ} (hy : y ∈ closure U \ {0}) {d r : ℝ}
      (dp : 0 < d) (hD : d ≤ ‖y‖) (hR : r ≤ (w*y).re) :
      ∀ᵐ t ∂μ, ‖g y t‖ ≤ C*(t^n*Real.exp (-r*t)+d⁻¹^2*(t^(n-2)*Real.exp (-r*t))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact norm_rotatedIntegrand_sector hC dp hn hD hR ht (bf _ (sC hy ht))
  have ON (d r : ℝ) : IsOpen (U ∩ {y : ℂ | d < ‖y‖} ∩ {y : ℂ | r < (w*y).re}) :=
    (oU.inter (isOpen_lt continuous_const continuous_norm)).inter
      (isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id)))
  have DA : AnalyticOnNhd ℂ (rotatedLaplace f n w) U := by
    apply DifferentiableOn.analyticOnNhd _ oU
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    let d := ‖y‖/2
    let r := (w*y).re/2
    have dp : 0 < d := half_pos (norm_pos_iff.mpr (win y hy))
    have rp : 0 < r := half_pos (wU y hy)
    obtain ⟨q,qp,hq⟩ := Metric.isOpen_iff.mp (ON d r) y
      ⟨⟨hy,half_lt_self (norm_pos_iff.mpr (win y hy))⟩,half_lt_self (wU y hy)⟩
    let δ := q/2
    have dpδ : 0 < δ := half_pos qp
    have mem {v : ℂ} (hv : v ∈ ball y (2*δ)) : (v ∈ U ∧ d < ‖v‖) ∧ r < (w*v).re :=
      hq (by simpa only [show 2*δ = q by unfold δ; ring] using hv)
    unfold rotatedLaplace
    apply (differentiableAt_id.pow _).mul
    apply differentiableAt_integral_of_dominated_holomorphic dpδ
      (B := fun t => C*(t^n*Real.exp (-r*t)+d⁻¹^2*(t^(n-2)*Real.exp (-r*t))))
    · exact fun v hv => mG ⟨subset_closure (mem hv).1.1,win v (mem hv).1.1⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht v hv
      have P : v*(t:ℂ) ∈ U := sU (mem hv).1.1 ht
      have F : DifferentiableAt ℂ (fun p : ℂ => f (p*(t:ℂ))) v :=
        ((df _ P).differentiableAt (oU.mem_nhds P)).comp v (by fun_prop)
      exact ((by fun_prop : DifferentiableAt ℂ (fun p : ℂ => (t:ℂ)^n*Complex.exp (-(w*p)*(t:ℂ))) v).mul
        F).differentiableWithinAt
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht v hv
      have P : v*(t:ℂ) ∈ U := sU (mem hv).1.1 ht
      exact norm_rotatedIntegrand_sector hC dp hn (mem hv).1.2.le (mem hv).2.le ht
        (bf _ ⟨subset_closure P,win _ P⟩)
    · exact integrable_sectorEnvelope n C (d⁻¹^2) rp
  have L₀ : Tendsto (fun t : ℝ => (t:ℂ)*z₀) (𝓝[≠] 1) (𝓝[≠] z₀) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [ofReal_one,one_mul] using (continuous_ofReal.mul_const z₀).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := ({1}ᶜ : Set ℝ))] with t ht
      simp only [mem_compl_iff,mem_singleton_iff] at ht ⊢
      intro e
      have H : (t:ℂ) = 1 := mul_right_cancel₀ (win z₀ h₀) (by simpa only [one_mul] using e)
      exact ht (by exact_mod_cast H)
  have E : ∃ᶠ y in 𝓝[≠] z₀, rotatedLaplace f n w y = rotatedLaplace f n w z₀ :=
    L₀.frequently (((eventually_gt_nhds (one_pos : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      (fun t ht => rotatedLaplace_real_scale f n w z₀ ht)).frequently
  have K := DA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const cU.isPreconnected h₀ E
  let l := 𝓝[U] z
  have hL : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hz
  let d := ‖z‖/2
  let r := (w*z).re/2
  have dp : 0 < d := half_pos (norm_pos_iff.mpr zne)
  have rp : 0 < r := half_pos wz
  have l₀ : Tendsto (fun y : ℂ => y) l (𝓝 z) := nhdsWithin_le_nhds
  have uL : ∀ᶠ y in l, y ∈ U := self_mem_nhdsWithin
  have dL : ∀ᶠ y in l, d < ‖y‖ :=
    l₀.eventually (continuousAt_const.eventually_lt (continuous_norm.continuousAt (x := z))
      (half_lt_self (norm_pos_iff.mpr zne)))
  have rL : ∀ᶠ y in l, r < (w*y).re :=
    l₀.eventually (continuousAt_const.eventually_lt
      ((continuous_re.comp (continuous_const.mul continuous_id)).continuousAt (x := z)) (half_lt_self wz))
  have A : Tendsto (fun y => ∫ t, g y t ∂μ) l (𝓝 (∫ t, g z t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => C*(t^n*Real.exp (-r*t)+d⁻¹^2*(t^(n-2)*Real.exp (-r*t))))
    · exact uL.mono fun y hy => mG ⟨subset_closure hy,win y hy⟩
    · filter_upwards [uL,dL,rL] with y hy hd hr
      exact bG ⟨subset_closure hy,win y hy⟩ dp hd.le hr.le
    · exact integrable_sectorEnvelope n C (d⁻¹^2) rp
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have M : MapsTo (fun y : ℂ => y*(t:ℂ)) U (closure U \ {0}) :=
        fun y hy => sC ⟨subset_closure hy,win y hy⟩ ht
      have I : Tendsto (fun y : ℂ => y*(t:ℂ)) l (𝓝[closure U \ {0}] (z*(t:ℂ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (l₀.mul_const _) (uL.mono M)
      have G := (cf _ (sC ⟨hz,zne⟩ ht)).tendsto.comp I
      exact (by fun_prop : Continuous (fun y : ℂ => (t:ℂ)^n*Complex.exp (-(w*y)*(t:ℂ)))).continuousAt.tendsto.comp l₀ |>.mul G
  have T : Tendsto (rotatedLaplace f n w) l (𝓝 (rotatedLaplace f n w z)) := (l₀.pow _).mul A
  exact tendsto_nhds_unique T (tendsto_const_nhds.congr' (uL.mono fun y hy => (K hy).symm))

end GLZ
