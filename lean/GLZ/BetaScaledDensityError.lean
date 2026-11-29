module

public import GLZ.BetaScaledBranchJets
public import GLZ.BetaScaledDensityMatch
import Mathlib.Analysis.Complex.Schwarz

/-! A fourth-order Schwarz bound for the even local Beta density. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric Filter Asymptotics
open scoped Topology

noncomputable def betaScaledDensityCoefficient (γ : ℝ) : ℝ :=
  (-γ^6+6*γ^5-3*γ^4-28*γ^3-3*γ^2+6*γ-1)/(24*(1+γ^2)^2)

theorem abs_betaScaledDensityCoefficient_le {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    |betaScaledDensityCoefficient γ| ≤ 1/4 := by
  let P := -γ^6+6*γ^5-3*γ^4-28*γ^3-3*γ^2+6*γ-1
  let D := 24*(1+γ^2)^2
  have Dp : 0 < D := by unfold D; positivity
  have g₃ : γ^3 ≤ γ^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hγ.2
  have g₄ : γ^4 ≤ γ^2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hγ.1 _) hγ.2).trans g₃
  have A : 0 ≤ γ^5-5*γ^4-8*γ^3+20*γ^2+11*γ+5 := by
    linarith only [g₃,g₄,pow_nonneg hγ.1 5,sq_nonneg γ,hγ.1]
  have B : 0 ≤ P+(1/4)*D := by
    rw [show P+(1/4)*D =
        (1-γ)*(γ^5-5*γ^4-8*γ^3+20*γ^2+11*γ+5) by unfold P D; ring]
    exact mul_nonneg (sub_nonneg.mpr hγ.2) A
  have C : 0 ≤ (1/4)*D-P := by
    rw [show (1/4)*D-P =
        γ^6+γ^4*(9-6*γ)+28*γ^3+15*(γ-1/5)^2+32/5 by unfold P D; ring]
    have e : 0 ≤ 9-6*γ := by linarith only [hγ.2]
    have p : 0 ≤ γ := hγ.1
    positivity
  refine abs_le.mpr ⟨(le_div_iff₀ Dp).mpr ?_,(div_le_iff₀ Dp).mpr ?_⟩
  · linarith only [B]
  · linarith only [C]

private theorem betaScaledDensityBranch_taylor_two {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    deriv (deriv (betaScaledDensityBranch γ)) 0/2 = (betaScaledDensityCoefficient γ:ℂ) := by
  have a : (1:ℂ)+(γ:ℂ)^2 ≠ 0 := by
    rw [← ofReal_pow,← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  rw [betaScaledDensityBranch_second hγ]
  simp only [betaScaledLeading,betaScaledDensityCoefficient]
  push_cast
  field_simp [a] <;> ring

private theorem betaScaledDensity_sub_quadratic_bigO {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    (fun w : ℂ => betaScaledDensityPair γ w-1-(betaScaledDensityCoefficient γ:ℂ)*w^2)
      =O[𝓝 0] (fun w : ℂ => ‖w‖^4) := by
  let M := betaScaledDensityBranch γ
  let c (n : ℕ) : ℂ := iteratedDeriv n M 0/n.factorial
  let P := FormalMultilinearSeries.ofScalars ℂ c
  have a : AnalyticAt ℂ M 0 := betaScaledDensityBranch_analytic hγ (by norm_num)
  have c₀ : c 0 = 1 := by
    simp only [c,iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one,M,betaScaledDensityBranch,
      betaScaledInverse_deriv_at_zero hγ,betaScaledInverse_zero hγ,zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,add_zero,zero_div,Complex.exp_zero,one_mul]
  have c₂ : c 2 = (betaScaledDensityCoefficient γ:ℂ) := by
    change iteratedDeriv (1+1) M 0/((2:ℕ).factorial:ℂ) = _
    rw [iteratedDeriv_succ',iteratedDeriv_one]
    norm_num [Nat.factorial]
    exact betaScaledDensityBranch_taylor_two hγ
  have h : (fun w : ℂ => M w-P.partialSum 4 w) =O[𝓝 0] (fun w : ℂ => ‖w‖^4) := by
    simpa only [P,c,zero_add] using a.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 4
  have T : Tendsto (fun w : ℂ => -w) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℂ))).tendsto
  have hneg : (fun w : ℂ => M (-w)-P.partialSum 4 (-w)) =O[𝓝 0] (fun w : ℂ => ‖w‖^4) := by
    refine (h.comp_tendsto T).congr (fun _ => rfl) (fun w => ?_)
    change ‖-w‖^4 = ‖w‖^4
    rw [norm_neg]
  have H := (h.add hneg).const_mul_left (1/2:ℂ)
  apply H.congr (fun w => ?_) (fun _ => rfl)
  simp only [P,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.ofScalars_apply_eq,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add,smul_eq_mul,c₀,c₂,betaScaledDensityPair,M]
  ring

theorem betaScaledDensityPair_error {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) :
    ‖betaScaledDensityPair γ w-1‖ ≤ (1/4)*‖w‖^2+(121/10)*‖w‖^4/(3/5)^4 := by
  let D := betaScaledDensityPair γ
  let C : ℂ := betaScaledDensityCoefficient γ
  let F (z : ℂ) := D z-1-C*z^2
  let S := ball (0:ℂ) (3/5)
  have Cb : ‖C‖ ≤ 1/4 := by simpa only [C,norm_real,Real.norm_eq_abs] using abs_betaScaledDensityCoefficient_le hγ
  have F₀ : F 0 = 0 := by simp [F,D,betaScaledDensityPair_zero hγ]
  have dF : DifferentiableOn ℂ F S := by
    intro z hz
    exact (((betaScaledDensityPair_analytic hγ z hz).sub analyticAt_const).sub
      (analyticAt_const.mul (analyticAt_id.pow 2))).differentiableAt.differentiableWithinAt
  have mF : MapsTo F S (closedBall (F 0) (121/10)) := by
    intro z hz
    have zs : ‖z‖ < 3/5 := by simpa only [S,mem_ball,dist_zero_right] using hz
    rw [mem_closedBall,F₀,dist_zero_right]
    have H := (norm_sub_le (D z-1) (C*z^2)).trans
      (add_le_add (norm_sub_le (D z) 1) le_rfl)
    rw [norm_one,norm_mul,norm_pow] at H
    have K := mul_le_mul Cb (pow_le_pow_left₀ (norm_nonneg _) zs.le 2) (sq_nonneg _) (by norm_num)
    exact H.trans (by linarith only [norm_betaScaledDensityPair_le hγ zs,K])
  have o : (fun z => F z-F 0) =o[𝓝 0] (fun z : ℂ => ‖z-0‖^3) := by
    rw [F₀]
    simp only [sub_zero]
    exact (betaScaledDensity_sub_quadratic_bigO hγ).trans_isLittleO
      (isLittleO_norm_pow_norm_pow (by decide : (3:ℕ) < 4))
  have b := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO dF mF o
    (show w ∈ S by simpa only [S,mem_ball,dist_zero_right] using hw)
  rw [dist_eq_norm,dist_zero_right,F₀,sub_zero,div_pow] at b
  have g : D w-1 = C*w^2+F w := by unfold F; ring
  rw [g]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow]
  exact add_le_add (mul_le_mul_of_nonneg_right Cb (sq_nonneg _))
    (b.trans_eq (by ring))

theorem betaScaledTimeDensity_error {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {t : ℂ} (ht : ‖t‖ < 21/100) :
    ‖betaScaledDensityPair (betaLocalGamma g) (betaScaledTimeRoot g t)-1‖ ≤
      (1/2)*‖t‖+300*‖t‖^2 := by
  let A := betaScaledLeading (betaLocalGamma g)
  let w := betaScaledTimeRoot g t
  have Ap : 0 < A := betaScaledLeading_pos _
  have A₀ : 29/50 ≤ A := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/17) (betaLocalGamma_mem hg).1 2
    unfold A betaScaledLeading
    linarith only [h]
  have z : ‖w‖^2 = ‖t‖/A := by
    rw [← norm_pow,show w^2 = t/(A:ℂ) from betaScaledTimeRoot_sq g t,norm_div,norm_real,Real.norm_of_nonneg Ap.le]
  apply (betaScaledDensityPair_error (betaLocalGamma_unit hg) (betaScaledTimeRoot_bound hg ht)).trans
  change (1/4)*‖w‖^2+(121/10)*‖w‖^4/(3/5)^4 ≤ _
  rw [show ‖w‖^4 = (‖w‖^2)^2 by ring,z]
  have z' : ‖t‖/A ≤ ‖t‖/(29/50) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) A₀
  have k := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) Ap.le) z' 2
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left z' (by norm_num)).trans
      (by norm_num [div_eq_mul_inv]; linarith only [norm_nonneg t])
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left k (by norm_num)) (by norm_num)).trans
      (by ring_nf; nlinarith only [sq_nonneg ‖t‖])

end GLZ.WaveNodes
