module

public import GLZ.BetaScaledCoordinates
public import GLZ.BetaScaledInverse

/-! The normalized local density is an even analytic function of the
square-root coordinate. Its norm is bounded on the entire inverse disk. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric

noncomputable def betaScaledDensityBranch (γ : ℝ) (w : ℂ) : ℂ :=
  let u := betaScaledInverse γ
  deriv u w*Complex.exp (((betaScaledLeading γ:ℂ)*w^2+((1-γ:ℝ):ℂ)*u w)/2)

noncomputable def betaScaledDensityPair (γ : ℝ) (w : ℂ) : ℂ :=
  (betaScaledDensityBranch γ w+betaScaledDensityBranch γ (-w))/2

theorem betaScaledInverse_time {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ ≤ 3/5) :
    betaScaledTime γ (betaScaledInverse γ w) = (betaScaledLeading γ:ℂ)*w^2 := by
  obtain ⟨U,e⟩ := betaScaledInverse_spec hγ hw
  have h := betaScaledCoord_sq hγ (U.trans (by norm_num))
  rw [e] at h
  exact ((div_eq_iff (ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne')).mp h.symm).trans (mul_comm _ _)

theorem betaScaledDensityBranch_analytic {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) : AnalyticAt ℂ (betaScaledDensityBranch γ) w := by
  let u := betaScaledInverse γ
  let D := ball (0:ℂ) (3/5)
  have hu : AnalyticOnNhd ℂ u D := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    exact (betaScaledInverse_deriv hγ (by simpa only [D,mem_ball,dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  have p : w ∈ D := by simpa only [D,mem_ball,dist_zero_right] using hw
  have d : AnalyticAt ℂ (deriv u) w := hu.deriv w p
  have A : AnalyticAt ℂ (fun z : ℂ => (betaScaledLeading γ:ℂ)*z^2) w :=
    analyticAt_const.mul (analyticAt_id.pow _)
  have B : AnalyticAt ℂ (fun z : ℂ => ((1-γ:ℝ):ℂ)*u z) w := analyticAt_const.mul (hu w p)
  exact d.mul (((A.add B).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).cexp)

theorem betaScaledDensityPair_analytic {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (betaScaledDensityPair γ) (ball (0:ℂ) (3/5)) := by
  intro w hw
  have p : ‖w‖ < 3/5 := by simpa only [mem_ball,dist_zero_right] using hw
  have n : ‖-w‖ < 3/5 := by simpa only [norm_neg] using p
  have A := (betaScaledDensityBranch_analytic hγ p).add
    ((betaScaledDensityBranch_analytic hγ n).comp (analyticAt_id.neg : AnalyticAt ℂ (fun z : ℂ => -z) w))
  exact A.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)

theorem betaScaledDensityPair_zero {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    betaScaledDensityPair γ 0 = 1 := by
  have h : betaScaledDensityBranch γ 0 = 1 := by
    simp only [betaScaledDensityBranch,betaScaledInverse_deriv_at_zero hγ,betaScaledInverse_zero hγ,
      zero_pow (show (2:ℕ) ≠ 0 by decide),mul_zero,add_zero,zero_div,Complex.exp_zero,one_mul]
  rw [betaScaledDensityPair,neg_zero,h]
  norm_num

private theorem norm_betaScaledDensityBranch_le {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) : ‖betaScaledDensityBranch γ w‖ ≤ 54/5 := by
  let u := betaScaledInverse γ w
  let a : ℂ := ((1-γ:ℝ):ℂ)*u
  let T : ℂ := (betaScaledLeading γ:ℂ)*w^2
  let K := (T+a)/2
  let P := (1-u)*(1+(γ:ℂ)*u)
  have U := (betaScaledInverse_spec hγ hw.le).1
  have q : ‖(γ:ℂ)*u‖ ≤ 3/4 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans U.le
  have l₁ : (1/4:ℝ) ≤ ‖1-u‖ := by
    have e := norm_sub_norm_le (1:ℂ) u
    rw [norm_one] at e
    linarith only [e,U]
  have l₂ : (1/4:ℝ) ≤ ‖1+(γ:ℂ)*u‖ := by
    have e := norm_sub_norm_le (1:ℂ) (-((γ:ℂ)*u))
    rw [norm_one,norm_neg,sub_neg_eq_add] at e
    linarith only [e,q]
  have pl : (1/16:ℝ) ≤ ‖P‖ := by
    unfold P
    rw [norm_mul]
    exact (show (1/16:ℝ) = (1/4)*(1/4) by norm_num).le.trans
      (mul_le_mul l₁ l₂ (by norm_num) (norm_nonneg _))
  have f : Complex.exp (-T) = Complex.exp a*P := by
    rw [← show betaScaledTime γ u = T from betaScaledInverse_time hγ hw.le,
      betaScaledTime_exp_neg hγ (U.trans (by norm_num))]
    unfold a P
    ring
  have b : Complex.exp (-(K+K)) = P := by
    rw [show -(K+K) = -T-a by unfold K; ring,Complex.exp_sub,f,mul_comm,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have e : ‖Complex.exp K‖^2 = ‖P‖⁻¹ := by
    rw [← norm_pow,pow_two,← Complex.exp_add,← neg_neg (K+K),Complex.exp_neg,b,norm_inv]
  have bound : ‖Complex.exp K‖ ≤ 4 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [e]
    exact (inv_anti₀ (by norm_num) pl).trans (by norm_num)
  change ‖deriv (betaScaledInverse γ) w*Complex.exp K‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul (norm_betaScaledInverse_deriv_le hγ hw) bound (norm_nonneg _) (by norm_num)).trans_eq
    (by norm_num)

theorem norm_betaScaledDensityPair_le {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 3/5) : ‖betaScaledDensityPair γ w‖ ≤ 11 := by
  have wn : ‖-w‖ < 3/5 := by simpa only [norm_neg] using hw
  have B := norm_add_le (betaScaledDensityBranch γ w) (betaScaledDensityBranch γ (-w))
  rw [betaScaledDensityPair,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith only [B,norm_betaScaledDensityBranch_le hγ hw,norm_betaScaledDensityBranch_le hγ wn]

end GLZ.WaveNodes
