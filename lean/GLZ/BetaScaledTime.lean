module

public import GLZ.ParametricHolomorphic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! In coordinates scaled by the distance to the right endpoint, the
Beta time is a square times an analytic integral of two reciprocals. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric MeasureTheory

noncomputable def betaScaledTime (γ : ℝ) (u : ℂ) : ℂ :=
  -((1-γ:ℝ):ℂ)*u-Complex.log (1-u)-Complex.log (1+(γ:ℂ)*u)

noncomputable def betaScaledSlope (γ : ℝ) (u : ℂ) : ℂ :=
  (1-u)⁻¹+(γ:ℂ)^2/(1+(γ:ℂ)*u)

noncomputable def betaScaledQuadratic (γ : ℝ) (u : ℂ) : ℂ :=
  ∫ s in Icc (0:ℝ) 1, (s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)

noncomputable def betaScaledLeading (γ : ℝ) : ℝ := (1+γ^2)/2

private theorem betaScaled_denominators {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ < 1) :
    0 < (1-u).re ∧ 0 < (1+(γ:ℂ)*u).re := by
  have e : ‖(γ:ℂ)*u‖ ≤ ‖u‖ := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hγ.2
  constructor
  · rw [sub_re,one_re]
    exact sub_pos.mpr ((re_le_norm u).trans_lt hu)
  · rw [add_re,one_re]
    linarith only [neg_le_of_abs_le (abs_re_le_norm ((γ:ℂ)*u)),e,hu]

theorem betaScaledTime_deriv {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ}
    (hu : ‖u‖ < 1) :
    HasDerivAt (betaScaledTime γ) (u*betaScaledSlope γ u) u := by
  obtain ⟨a,b⟩ := betaScaled_denominators hγ hu
  have A : 1-u ≠ 0 := by intro e; rw [e,zero_re] at a; exact (lt_irrefl _ a)
  have B : 1+(γ:ℂ)*u ≠ 0 := by intro e; rw [e,zero_re] at b; exact (lt_irrefl _ b)
  have L : HasDerivAt (fun w : ℂ => 1-w) (-1:ℂ) u := by simpa using (hasDerivAt_id u).const_sub 1
  have R : HasDerivAt (fun w : ℂ => 1+(γ:ℂ)*w) (γ:ℂ) u := by
    simpa using ((hasDerivAt_id u).const_mul (γ:ℂ)).const_add 1
  have D := (((hasDerivAt_id u).const_mul (-((1-γ:ℝ):ℂ))).sub
    ((Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl a))).comp u L)).sub
      ((Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl b))).comp u R)
  change HasDerivAt (betaScaledTime γ) _ u at D
  convert D using 1
  simp only [betaScaledSlope,ofReal_sub,ofReal_one,mul_one]
  have B' : 1+u*(γ:ℂ) ≠ 0 := by rw [mul_comm u]; exact B
  field_simp [A,B] <;> ring_nf
  all_goals field_simp [B'] <;> ring

private theorem norm_betaScaledSlope_le {γ R : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ R) (hR : R < 1) :
    ‖betaScaledSlope γ u‖ ≤ (1+γ^2)/(1-R) := by
  have p : 0 < 1-R := sub_pos.mpr hR
  have g : ‖(γ:ℂ)*u‖ ≤ R := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans hu
  have V : 1-R ≤ ‖1-u‖ := by
    have b := norm_sub_norm_le (1:ℂ) u
    rw [norm_one] at b
    linarith only [b,hu]
  have W : 1-R ≤ ‖1+(γ:ℂ)*u‖ := by
    have b := norm_sub_norm_le (1:ℂ) (-((γ:ℂ)*u))
    rw [norm_one,norm_neg,sub_neg_eq_add] at b
    linarith only [b,g]
  unfold betaScaledSlope
  apply (norm_add_le _ _).trans
  rw [norm_inv,norm_div,norm_pow,norm_real,Real.norm_of_nonneg hγ.1,add_div]
  exact add_le_add (by simpa only [one_div] using inv_anti₀ p V)
    (div_le_div_of_nonneg_left (sq_nonneg _) p W)

private theorem norm_betaScaled_u {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : ℂ) :
    ‖(s:ℂ)*u‖ ≤ ‖u‖ := by
  rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

theorem betaScaledTime_as_quadratic {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    betaScaledTime γ u = u^2*betaScaledQuadratic γ u := by
  let K (s : ℝ) := (s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)
  let F (s : ℝ) := betaScaledTime γ ((s:ℂ)*u)
  have d (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : HasDerivAt F (u^2*K s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have H := (norm_betaScaled_u hs u).trans_lt hu
    have a := betaScaledTime_deriv hγ H
    have b : HasDerivAt (fun w : ℂ => w*u) u (s:ℂ) := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id (s:ℂ)).mul_const u
    have D := (a.comp (s:ℂ) b).comp_ofReal
    change HasDerivAt F _ s at D
    convert D using 1
    unfold K
    ring
  have C : ContinuousOn (fun s => u^2*K s) (Icc 0 1) := by
    intro s hs
    obtain ⟨A,B⟩ := betaScaled_denominators hγ ((norm_betaScaled_u hs u).trans_lt hu)
    have A₀ : 1-(s:ℂ)*u ≠ 0 := by intro e; rw [e,zero_re] at A; exact (lt_irrefl _ A)
    have B₀ : 1+(γ:ℂ)*((s:ℂ)*u) ≠ 0 := by intro e; rw [e,zero_re] at B; exact (lt_irrefl _ B)
    unfold K betaScaledSlope
    fun_prop (disch := assumption)
  have i := C.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d i
  have F₀ : F 0 = 0 := by simp [F,betaScaledTime]
  have F₁ : F 1 = betaScaledTime γ u := by simp [F]
  rw [F₀,F₁,sub_zero,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at e
  exact e.symm

theorem betaScaledQuadratic_differentiable {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    DifferentiableAt ℂ (betaScaledQuadratic γ) u := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F (w : ℂ) (s : ℝ) := (s:ℂ)*betaScaledSlope γ ((s:ℂ)*w)
  let R := (1+‖u‖)/2
  let δ := (1-‖u‖)/4
  have δp : 0 < δ := by unfold δ; linarith
  have Ru : R < 1 := by unfold R; linarith
  have W (w : ℂ) (hw : w ∈ ball u (2*δ)) : ‖w‖ ≤ R := by
    rw [mem_ball,dist_eq_norm] at hw
    have e := norm_add_le (w-u) u
    rw [sub_add_cancel] at e
    unfold R δ at *
    linarith only [e,hw]
  have den (w : ℂ) (hw : ‖w‖ ≤ R) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      1-(s:ℂ)*w ≠ 0 ∧ 1+(γ:ℂ)*((s:ℂ)*w) ≠ 0 := by
    obtain ⟨a,b⟩ := betaScaled_denominators hγ ((norm_betaScaled_u hs w).trans (hw) |>.trans_lt Ru)
    exact ⟨fun e => by rw [e,zero_re] at a; exact lt_irrefl _ a,
      fun e => by rw [e,zero_re] at b; exact lt_irrefl _ b⟩
  have M (w : ℂ) (hw : w ∈ ball u (2*δ)) : AEStronglyMeasurable (F w) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Icc
    intro s hs
    obtain ⟨A,B⟩ := den w (W w hw) s hs
    unfold F betaScaledSlope
    fun_prop (disch := assumption)
  let c := (1+γ^2)/(1-R)
  have i : Integrable (fun _ : ℝ => c) μ := continuous_const.continuousOn.integrableOn_Icc
  change DifferentiableAt ℂ (fun w => ∫ s, F w s ∂μ) u
  apply differentiableAt_integral_of_dominated_holomorphic δp M _ _ i
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc] with s hs w hw
    obtain ⟨A,B⟩ := den w (W w hw) s hs
    unfold F betaScaledSlope
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := assumption)
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc] with s hs w hw
    have U : ‖(s:ℂ)*w‖ ≤ R := (norm_betaScaled_u hs w).trans (W w hw)
    unfold F
    rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_betaScaledSlope_le hγ U Ru)

end GLZ.WaveNodes
