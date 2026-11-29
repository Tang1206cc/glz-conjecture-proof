module

public import GLZ.BetaDensityLaplace
public import GLZ.BetaLocalVariation
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The two densities are decreasing on the tail. The variation of
their difference is bounded by their values at the start of the tail. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

private theorem angularCurvature_pos {g x : ℝ} (hg : |g| ≤ 1)
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) : 0 < angularCurvature g x := by
  have c := Real.cos_pos_of_mem_Ioo hx
  have c₂ : Real.cos x^2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.sin x)]
  have d : (2:ℝ) ≤ 2/Real.cos x^2 := (le_div_iff₀ (sq_pos_of_pos c)).mpr (by linarith)
  have h : |g*Real.sin x| ≤ 1 := by
    rw [abs_mul]
    have A := mul_le_mul hg (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one
    simpa only [mul_one] using A
  unfold angularCurvature
  linarith only [d,(abs_le.mp h).1]

theorem realBetaDensity_deriv_nonpos {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    deriv (realBetaDensity g) t ≤ 0 := by
  let x := betaTimeRight g t
  let y := betaTimeLeft g t
  have C := (stationaryAngle_spec g).1
  have hx := (betaTimeRight_spec hg ht).1
  have hy := (betaTimeLeft_spec hg ht).1
  have X : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨C.1.trans hx.1,hx.2⟩
  have Y : y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨hy.1,hy.2.trans C.2⟩
  have px : 0 < angularSlope g x := by
    rw [← (stationaryAngle_spec g).2.2]
    exact angularSlope_strictMono hg C X hx.1
  have py : angularSlope g y < 0 := by
    rw [← (stationaryAngle_spec g).2.2]
    exact angularSlope_strictMono hg Y C hy.2
  have q : (angularSlope g y)^3 < 0 := Odd.pow_neg (by decide : Odd (3:ℕ)) py
  rw [(realBetaDensity_derivative hg ht).deriv]
  exact add_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (angularCurvature_pos hg X).le)
    (pow_nonneg px.le _)) (div_nonpos_of_nonneg_of_nonpos (angularCurvature_pos hg Y).le q.le)

theorem realBetaDensity_antitone {g : ℝ} (hg : |g| ≤ 1) :
    AntitoneOn (realBetaDensity g) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun t ht => (realBetaDensity_derivative hg ht).continuousAt.continuousWithinAt)
    (fun t ht => (realBetaDensity_derivative hg (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  exact realBetaDensity_deriv_nonpos hg (interior_subset ht)

theorem realBetaDensity_tail {g a : ℝ} (hg : |g| ≤ 1) (ha : 0 < a) :
    Tendsto (realBetaDensity g) atTop (𝓝 0) ∧
      IntegrableOn (deriv (realBetaDensity g)) (Ioi a) ∧
      (∫ t in Ioi a, deriv (realBetaDensity g) t) = -realBetaDensity g a := by
  let f := realBetaDensity g
  let h (x : ℝ) := f (max a x)
  have hp (x : ℝ) : 0 < max a x := ha.trans_le (le_max_left _ _)
  have H : Antitone h := fun x y h => realBetaDensity_antitone hg (hp x) (hp y) (max_le_max_left a h)
  have B : BddBelow (range h) := ⟨0,by rintro _ ⟨x,rfl⟩; exact (realBetaDensity_pos hg (hp x)).le⟩
  have T := tendsto_atTop_ciInf H B
  have V : Tendsto f atTop (𝓝 (iInf h)) := by
    apply T.congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    unfold h
    rw [max_eq_right ht]
  have D (x : ℝ) (hx : x ∈ Ici a) : HasDerivAt f (deriv f x) x :=
    (realBetaDensity_derivative hg (ha.trans_le hx)).differentiableAt.hasDerivAt
  have I := integrableOn_Ioi_deriv_of_nonpos' D
    (fun x hx => realBetaDensity_deriv_nonpos hg (ha.trans hx)) V
  have F : IntegrableOn f (Ioi a) := by
    have K := (centeredBeta_density hg (u := 0) (by simp)).1
    have L : IntegrableOn (fun x => (f x:ℂ)) (Ioi 0) := by simpa only
      [mul_zero,Complex.exp_zero,mul_one] using K
    have M := Complex.reCLM.integrable_comp L
    have N : IntegrableOn f (Ioi 0) := by
      unfold IntegrableOn
      simpa only [Function.comp_def,reCLM_apply,ofReal_re] using M
    exact N.mono_set (Ioi_subset_Ioi ha.le)
  have z := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x hx => D x hx.le) I F
  exact ⟨z,I,by simpa only [zero_sub] using
    integral_Ioi_of_hasDerivAt_of_nonpos' D (fun x hx => realBetaDensity_deriv_nonpos hg (ha.trans hx)) z⟩

private theorem square_root_tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1/(2*t*Real.sqrt t)) (Ioi a) ∧
      (∫ t in Ioi a, 1/(2*t*Real.sqrt t)) = (Real.sqrt a)⁻¹ := by
  let f (t : ℝ) := (Real.sqrt t)⁻¹
  let D (t : ℝ) := -(1/(2*t*Real.sqrt t))
  have T : Tendsto f atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have d (t : ℝ) (ht : t ∈ Ici a) : HasDerivAt f (D t) t := by
    have tp := ha.trans_le ht
    have p := Real.sqrt_pos.mpr tp
    have h := (Real.hasDerivAt_sqrt tp.ne').inv p.ne'
    convert h using 1
    unfold D
    rw [Real.sq_sqrt tp.le]
    ring
  have b (t : ℝ) (ht : t ∈ Ioi a) : D t ≤ 0 := by
    have tp := ha.trans ht
    unfold D
    rw [neg_nonpos]
    positivity
  have I := integrableOn_Ioi_deriv_of_nonpos' d b T
  have E := integral_Ioi_of_hasDerivAt_of_nonpos' d b T
  have I' : IntegrableOn (fun t : ℝ => 1/(2*t*Real.sqrt t)) (Ioi a) :=
    I.neg.congr (Eventually.of_forall fun t => neg_neg _)
  refine ⟨I',?_⟩
  unfold D f at E
  rw [integral_neg,zero_sub] at E
  exact neg_injective E

theorem normalizedBetaErrorSlope_tail {g a : ℝ} (hg : |g| ≤ 1) (ha : 0 < a) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi a) ∧
    (∫ t in Ioi a, |normalizedBetaErrorSlope g t|) ≤
      realBetaDensity g a/betaDensityLeading g+(Real.sqrt a)⁻¹ := by
  let A := betaDensityLeading g
  let f := realBetaDensity g
  let h (t : ℝ) := 1/(2*t*Real.sqrt t)
  have ap := betaDensityLeading_pos g
  obtain ⟨_,B,E⟩ := realBetaDensity_tail hg ha
  obtain ⟨C,D⟩ := square_root_tail ha
  have I : IntegrableOn (fun t => -deriv f t/A) (Ioi a) := B.neg.div_const _
  have J : IntegrableOn (fun t => -deriv f t/A+h t) (Ioi a) := I.add C
  have P (t : ℝ) (ht : t ∈ Ioi a) : |normalizedBetaErrorSlope g t| ≤ -deriv f t/A+h t := by
    have tp := ha.trans ht
    have d := (realBetaDensity_deriv_nonpos hg tp)
    have q : 0 ≤ h t := by unfold h; positivity
    have N : deriv f t/A ≤ 0 := div_nonpos_of_nonpos_of_nonneg d ap.le
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonpos N,abs_of_nonneg q,neg_div])
  have m : AEStronglyMeasurable (fun t => |normalizedBetaErrorSlope g t|) (volume.restrict (Ioi a)) := by
    unfold normalizedBetaErrorSlope
    have R : Measurable h := by unfold h; fun_prop
    exact (continuous_abs.measurable.comp (((measurable_deriv f).div_const _).add R)).aestronglyMeasurable
  have v : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi a) :=
    J.mono' m ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs,abs_abs]
      exact P t ht)
  refine ⟨v,(setIntegral_mono_on v J measurableSet_Ioi P).trans_eq ?_⟩
  rw [integral_add I C,D]
  change (∫ t in Ioi a, -deriv f t/A)+(Real.sqrt a)⁻¹ = _
  have e : (∫ t in Ioi a, deriv f t) = -f a := E
  simp only [div_eq_mul_inv,integral_mul_const,integral_neg,e,neg_neg,f,A]

end GLZ.WaveNodes
