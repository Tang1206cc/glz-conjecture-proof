module

public import GLZ.BetaScaledBounds
public import GLZ.CompactInverseFiber
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact inversion in the disk of the scaled square-root coordinate.
The boundary has no fibers over the smaller disk and each interior
fiber is regular. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric Filter MeasureTheory
open scoped Topology

noncomputable def betaScaledRoot (γ : ℝ) (u : ℂ) : ℂ :=
  (betaScaledQuadratic γ u/(betaScaledLeading γ:ℂ))^(1/2:ℂ)

noncomputable def betaScaledCoord (γ : ℝ) (u : ℂ) : ℂ :=
  u*betaScaledRoot γ u

theorem betaScaledLeading_pos (γ : ℝ) : 0 < betaScaledLeading γ := by
  unfold betaScaledLeading
  positivity

theorem betaScaledQuadratic_zero (γ : ℝ) :
    betaScaledQuadratic γ 0 = (betaScaledLeading γ:ℂ) := by
  have h : (∫ s in Icc (0:ℝ) 1, (s:ℂ)) = ((1/2:ℝ):ℂ) := by
    rw [integral_complex_ofReal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    have h : (∫ s in (0:ℝ)..1, s^1) = 1/2 := by rw [integral_pow]; norm_num
    rw [show (fun s : ℝ => s^1) = fun s => s from funext pow_one] at h
    rw [h]
  unfold betaScaledQuadratic betaScaledSlope betaScaledLeading
  simp only [mul_zero,sub_zero,add_zero,inv_one,div_one]
  rw [integral_mul_const,h]
  push_cast
  ring

theorem betaScaledRoot_zero (γ : ℝ) : betaScaledRoot γ 0 = 1 := by
  unfold betaScaledRoot
  rw [betaScaledQuadratic_zero,div_self (ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne'),one_cpow]

theorem betaScaledRoot_sq (γ : ℝ) (u : ℂ) :
    (betaScaledRoot γ u)^2 = betaScaledQuadratic γ u/(betaScaledLeading γ:ℂ) := by
  rw [betaScaledRoot,← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]

theorem betaScaledCoord_sq {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    (betaScaledCoord γ u)^2 = betaScaledTime γ u/(betaScaledLeading γ:ℂ) := by
  rw [betaScaledCoord,mul_pow,betaScaledRoot_sq,betaScaledTime_as_quadratic hγ hu]
  ring

theorem betaScaledRoot_analyticAt {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) : AnalyticAt ℂ (betaScaledRoot γ) u := by
  let U := ball (0:ℂ) 1
  have uU : u ∈ U := by simpa only [U,mem_ball,dist_zero_right] using hu.trans_lt (by norm_num : (3/4:ℝ) < 1)
  have D : DifferentiableOn ℂ (betaScaledQuadratic γ) U := by
    intro v hv
    exact (betaScaledQuadratic_differentiable hγ (by simpa only [U,mem_ball,dist_zero_right] using hv)).differentiableWithinAt
  have B := betaScaledQuadratic_lower hγ hu
  have P := betaScaledLeading_pos γ
  have H : 0 < (betaScaledQuadratic γ u/(betaScaledLeading γ:ℂ)).re := by
    rw [div_eq_mul_inv,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_pos ((mul_pos (by norm_num) P).trans_le B) (inv_pos.mpr P)
  have a : AnalyticAt ℂ (fun v => betaScaledQuadratic γ v/(betaScaledLeading γ:ℂ)) u :=
    ((D.analyticOnNhd isOpen_ball) u uU).div analyticAt_const (ofReal_ne_zero.mpr P.ne')
  exact a.cpow analyticAt_const (mem_slitPlane_iff.mpr (Or.inl H))

theorem betaScaledCoord_analyticAt {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) : AnalyticAt ℂ (betaScaledCoord γ) u :=
  analyticAt_id.mul (betaScaledRoot_analyticAt hγ hu)

theorem betaScaledCoord_slope_relation {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) :
    2*betaScaledCoord γ u*deriv (betaScaledCoord γ) u =
      u*betaScaledSlope γ u/(betaScaledLeading γ:ℂ) := by
  have u₀ : u ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right] using hu.trans_lt (by norm_num : (3/4:ℝ) < 1)
  have E : (fun u => betaScaledCoord γ u ^ 2) =ᶠ[𝓝 u]
      fun u => betaScaledTime γ u/(betaScaledLeading γ:ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds u₀] with v hv
    exact betaScaledCoord_sq hγ (by simpa only [mem_ball,dist_zero_right] using hv)
  have L := (betaScaledCoord_analyticAt hγ hu).differentiableAt.hasDerivAt.pow 2
  have R := (betaScaledTime_deriv hγ (by simpa only [mem_ball,dist_zero_right] using u₀)).div_const
    (betaScaledLeading γ:ℂ)
  have e := (L.congr_of_eventuallyEq E.symm).unique R
  simpa only [Nat.cast_ofNat,show (2-1:ℕ) = 1 by decide,pow_one] using e

private theorem betaScaledCoord_deriv_zero {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    HasDerivAt (betaScaledCoord γ) 1 0 := by
  have h := (hasDerivAt_id (0:ℂ)).mul (betaScaledRoot_analyticAt hγ
    (by norm_num : ‖(0:ℂ)‖ ≤ 3/4)).differentiableAt.hasDerivAt
  change HasDerivAt (betaScaledCoord γ) _ 0 at h
  simpa only [id_eq,zero_mul,add_zero,one_mul,betaScaledRoot_zero] using h

theorem betaScaledCoord_deriv_ne {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) : deriv (betaScaledCoord γ) u ≠ 0 := by
  by_cases E : u = 0
  · subst u
    rw [(betaScaledCoord_deriv_zero hγ).deriv]
    exact one_ne_zero
  · intro Z
    have h := betaScaledCoord_slope_relation hγ hu
    rw [Z,mul_zero] at h
    have S : betaScaledSlope γ u ≠ 0 := by
      have L := betaScaledSlope_lower hγ hu
      intro e
      rw [e,zero_re] at L
      exact (not_le_of_gt (mul_pos (by norm_num) (betaScaledLeading_pos γ))) L
    exact (div_ne_zero (mul_ne_zero E S) (ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne')) h.symm

private theorem betaScaledCoord_norm_sq_lower {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) : (13/20)*‖u‖^2 ≤ ‖betaScaledCoord γ u‖^2 := by
  have p := betaScaledLeading_pos γ
  unfold betaScaledCoord
  rw [norm_mul,mul_pow,← norm_pow (betaScaledRoot γ u),betaScaledRoot_sq,norm_div,norm_real,
    Real.norm_of_nonneg p.le,mul_comm (13/20:ℝ)]
  have l : (13/20:ℝ) ≤ ‖betaScaledQuadratic γ u‖/betaScaledLeading γ :=
    (le_div_iff₀ p).mpr ((betaScaledQuadratic_lower hγ hu).trans (re_le_norm _))
  exact mul_le_mul_of_nonneg_left l (sq_nonneg _)

theorem betaScaledCoord_inverse_exists {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 3/5) : ∃! u : ℂ, ‖u‖ ≤ 3/4 ∧ betaScaledCoord γ u = w := by
  let K := closedBall (0:ℂ) (3/4)
  let C := betaScaledCoord γ
  let J (s : ℝ) := (s:ℂ)*w
  have Kc : IsCompact K := isCompact_closedBall _ _
  have Cf : ContinuousOn C K := by
    intro u hu
    exact (betaScaledCoord_analyticAt hγ (by simpa only [K,mem_closedBall,dist_zero_right] using hu)).continuousAt.continuousWithinAt
  have Cj : Continuous J := by unfold J; fun_prop
  have reg (s : ℝ) (hs : s ∈ Icc 0 1) (u : ℂ) (hu : u ∈ K) (e : C u = J s) :
      u ∈ interior K ∧ ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt C d u := by
    have u₀ : ‖u‖ ≤ 3/4 := by simpa only [K,mem_closedBall,dist_zero_right] using hu
    have W : ‖C u‖ ≤ 3/5 := by
      rw [e,show J s = (s:ℂ)*w from rfl,norm_mul,norm_real,Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hw
    have k : ‖u‖ < 3/4 := lt_of_le_of_ne u₀ (fun e => by
      have d := betaScaledCoord_norm_sq_lower hγ u₀
      rw [e] at d
      nlinarith only [d,pow_le_pow_left₀ (norm_nonneg _) W 2])
    refine ⟨interior_maximal ball_subset_closedBall isOpen_ball ?_,deriv C u,?_⟩
    · simpa only [mem_ball,dist_zero_right] using k
    · exact ⟨betaScaledCoord_deriv_ne hγ u₀,(betaScaledCoord_analyticAt hγ u₀).hasStrictDerivAt⟩
  have start : ∃! u : ℂ, u ∈ K ∧ C u = J 0 := by
    refine ⟨0,⟨mem_closedBall_self (by norm_num),by simp [C,J,betaScaledCoord]⟩,?_⟩
    intro u ⟨hu,e⟩
    have d := betaScaledCoord_norm_sq_lower hγ
      (by simpa only [K,mem_closedBall,dist_zero_right] using hu)
    change _ ≤ ‖C u‖^2 at d
    rw [e,show J 0 = 0 by simp [J],norm_zero] at d
    exact norm_eq_zero.mp (by nlinarith only [d,norm_nonneg u])
  simpa only [K,mem_closedBall,dist_zero_right,C,J,ofReal_one,one_mul] using
    existsUnique_regular_fiber_along_path Kc Cf Cj reg start 1 ⟨zero_le_one,le_rfl⟩

noncomputable def betaScaledInverse (γ : ℝ) (w : ℂ) : ℂ :=
  Classical.epsilon fun u => ‖u‖ ≤ 3/4 ∧ betaScaledCoord γ u = w

theorem betaScaledInverse_spec {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 3/5) :
    ‖betaScaledInverse γ w‖ < 3/4 ∧ betaScaledCoord γ (betaScaledInverse γ w) = w := by
  obtain ⟨hu,e⟩ := Classical.epsilon_spec (betaScaledCoord_inverse_exists hγ hw).exists
  change ‖betaScaledInverse γ w‖ ≤ 3/4 at hu
  change betaScaledCoord γ (betaScaledInverse γ w) = w at e
  refine ⟨lt_of_le_of_ne hu (fun H => ?_),e⟩
  have L := betaScaledCoord_norm_sq_lower hγ hu
  rw [H,e] at L
  nlinarith only [L,pow_le_pow_left₀ (norm_nonneg _) hw 2]

theorem betaScaledInverse_zero {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) : betaScaledInverse γ 0 = 0 := by
  have h : ‖(0:ℂ)‖ ≤ 3/5 := by norm_num
  have S := betaScaledInverse_spec hγ h
  exact (betaScaledCoord_inverse_exists hγ h).unique ⟨S.1.le,S.2⟩
    ⟨by norm_num, by simp only [betaScaledCoord,zero_mul]⟩

theorem betaScaledInverse_deriv {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) :
    HasDerivAt (betaScaledInverse γ) (deriv (betaScaledCoord γ) (betaScaledInverse γ w))⁻¹ w := by
  let C := betaScaledCoord γ
  let u := betaScaledInverse γ w
  obtain ⟨I,E⟩ := betaScaledInverse_spec hγ hw.le
  have d : HasStrictDerivAt C (deriv C u) u := (betaScaledCoord_analyticAt hγ I.le).hasStrictDerivAt
  have n : deriv C u ≠ 0 := betaScaledCoord_deriv_ne hγ I.le
  let V := d.localInverse C (deriv C u) u n
  have wEq : C u = w := E
  have e : V w = u := by
    rw [← wEq]
    exact (d.eventually_left_inverse n).self_of_nhds
  have D : HasDerivAt V (deriv C u)⁻¹ w := by
    rw [← wEq]
    exact (d.to_localInverse n).hasDerivAt
  have H : ∀ᶠ p in 𝓝 w, C (V p) = p := by
    rw [← wEq]
    exact d.eventually_right_inverse n
  have a : w ∈ ball (0:ℂ) (3/5) := by simpa only [mem_ball,dist_zero_right] using hw
  have b : V w ∈ ball (0:ℂ) (3/4) := by simpa only [e,mem_ball,dist_zero_right] using I
  apply D.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds a,D.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds b),H]
    with p hp hv hE
  have h : ‖p‖ ≤ 3/5 := (by simpa only [mem_ball,dist_zero_right] using hp : ‖p‖ < 3/5).le
  have j : ‖V p‖ ≤ 3/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖V p‖ < 3/4).le
  have S := betaScaledInverse_spec hγ h
  exact (betaScaledCoord_inverse_exists hγ h).unique ⟨S.1.le,S.2⟩ ⟨j,hE⟩

theorem betaScaledInverse_deriv_analyticOnNhd {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (deriv (betaScaledInverse γ)) (ball (0:ℂ) (3/5)) := by
  apply (DifferentiableOn.analyticOnNhd _ isOpen_ball).deriv
  intro w hw
  exact (betaScaledInverse_deriv hγ (by simpa only [mem_ball,dist_zero_right] using hw)).differentiableAt.differentiableWithinAt

theorem betaScaledInverse_deriv_at_zero {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    deriv (betaScaledInverse γ) 0 = 1 := by
  rw [(betaScaledInverse_deriv hγ (by norm_num : ‖(0:ℂ)‖ < 3/5)).deriv,
    betaScaledInverse_zero hγ,(betaScaledCoord_deriv_zero hγ).deriv,inv_one]

theorem norm_betaScaledInverse_deriv_le {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) : ‖deriv (betaScaledInverse γ) w‖ ≤ 27/10 := by
  by_cases E : w = 0
  · rw [E,betaScaledInverse_deriv_at_zero hγ,norm_one]
    norm_num
  let u := betaScaledInverse γ w
  let A := betaScaledLeading γ
  let Q := betaScaledRoot γ u
  let D := deriv (betaScaledCoord γ) u
  let S := betaScaledSlope γ u
  have P := betaScaledLeading_pos γ
  obtain ⟨hu,e⟩ := betaScaledInverse_spec hγ hw.le
  have un : u ≠ 0 := by
    intro q
    exact E (by simpa only [show betaScaledInverse γ w = 0 from q,betaScaledCoord,zero_mul] using e.symm)
  have a : (8/7)*A ≤ ‖S‖ := (betaScaledSlope_lower hγ hu.le).trans (re_le_norm _)
  have sp : 0 < ‖S‖ := (mul_pos (by norm_num) P).trans_le a
  have L : ‖Q‖^2 ≤ 23/10 := by
    rw [← norm_pow,show Q^2 = _ from betaScaledRoot_sq γ u,norm_div,norm_real,Real.norm_of_nonneg P.le]
    exact (div_le_iff₀ P).mpr (norm_betaScaledQuadratic_le hγ hu.le)
  have q : ‖Q‖ ≤ 38/25 := by
    by_contra! h
    nlinarith only [L,pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 38/25) (by decide : (2:ℕ) ≠ 0)]
  have H := betaScaledCoord_slope_relation hγ hu.le
  change 2*(u*Q)*D = u*S/(A:ℂ) at H
  have h : (2*(A:ℂ)*Q)*D = S := by
    have W := congrArg (fun z : ℂ => (A:ℂ)*z) H
    have an : (A:ℂ) ≠ 0 := ofReal_ne_zero.mpr P.ne'
    field_simp [an] at W
    linear_combination W
  have hp : D ≠ 0 := betaScaledCoord_deriv_ne hγ hu.le
  have eq : D⁻¹ = (2*(A:ℂ)*Q)/S := by
    apply (eq_div_iff (norm_pos_iff.mp sp)).mpr
    rw [← h,← mul_comm D,← mul_assoc,inv_mul_cancel₀ hp,one_mul]
  rw [(betaScaledInverse_deriv hγ hw).deriv,show (deriv (betaScaledCoord γ) u)⁻¹ = _ from eq,
    norm_div,norm_mul,norm_mul,norm_real,show ‖(2:ℂ)‖ = 2 by norm_num,Real.norm_of_nonneg P.le]
  apply (div_le_iff₀ sp).mpr
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans
    ((show 2*A*(38/25) ≤ (27/10)*((8/7)*A) by nlinarith only [P]).trans
      (mul_le_mul_of_nonneg_left a (by norm_num)))

end GLZ.WaveNodes
