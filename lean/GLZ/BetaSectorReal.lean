module

public import GLZ.BetaSectorDensity
public import GLZ.BetaDensitySineFormula

/-! The two complex inverse branches restrict to the real Beta
pushforward. Their complex density therefore continues its Laplace integral. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

private theorem beta_real_gap_pos {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) : 0 < 1-z^2 := by
  have a := abs_lt.mpr hz
  have b := mul_lt_mul_of_pos_right a (add_pos_of_nonneg_of_pos (abs_nonneg z) zero_lt_one)
  rw [mul_add,one_mul,← sq,sq_abs] at b
  nlinarith only [b]

private theorem betaSector_real_time {g t z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1)
    (e : realBetaTime g z = t) :
    betaPeak g-t = g*z+Real.log (1-z^2) ∧
      betaSectorFun g (z:ℂ) = betaSectorTarget g (t:ℂ) := by
  have h := beta_real_gap_pos hz
  have T : betaPeak g-t = g*z+Real.log (1-z^2) := by
    unfold realBetaTime at e
    linarith only [e]
  have E : Real.exp (g*z)*(1-z^2) = Real.exp (betaPeak g-t) := by
    rw [T,Real.exp_add,Real.exp_log h]
  exact ⟨T,by simpa only [betaSectorFun,betaSectorTarget,ofReal_exp,ofReal_mul,ofReal_sub,
    ofReal_one,ofReal_pow] using congrArg Complex.ofReal E⟩

private theorem sineBetaSlope_factor (g z : ℝ) :
    sineBetaSlope g z = (z-betaStationary g)*(2+g*(z+betaStationary g)) := by
  have e := (betaStationary_spec g).2.1
  unfold sineBetaSlope sineBetaGap
  linear_combination -e

private theorem real_in_sector {t : ℝ} (ht : 0 < t) : (t:ℂ) ∈ betaTimeSector := by
  change 0 < (t:ℂ).re ∧ |(t:ℂ).im| < (11/10)*(t:ℂ).re
  simpa only [ofReal_re,ofReal_im,abs_zero] using
    (show 0 < t ∧ 0 < (11/10)*t from ⟨ht,mul_pos (by norm_num) ht⟩)

private theorem betaSectorBranchDensity_ofReal {g t z : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (right : Bool) (hz : z ∈ Ioo (-1:ℝ) 1)
    (side : if right then betaStationary g < z else z < betaStationary g)
    (T : realBetaTime g z = t) :
    betaSectorBranchDensity g right (t:ℂ) =
      ((Real.sqrt (1-z^2)/sineBetaSlope g z:ℝ):ℂ) := by
  have zn : ‖(z:ℂ)‖ < 2 := by
    rw [norm_real,Real.norm_eq_abs]
    exact (abs_lt.mpr hz).trans (by norm_num)
  obtain ⟨E,f⟩ := betaSector_real_time hz T
  have Z := betaSectorInverse_eq_of_solution hg (real_in_sector ht) right zn
    (by simpa only [ofReal_re] using side) f
  have gap := beta_real_gap_pos hz
  have R : Real.exp ((betaPeak g-t-g*z)/2)=Real.sqrt (1-z^2) := by
    rw [show betaPeak g-t-g*z = Real.log (1-z^2) by linarith only [E],
      Real.sqrt_eq_rpow,Real.rpow_def_of_pos gap]
    congr 1
    ring
  have W : betaSectorWeight g (t:ℂ) (z:ℂ) = (Real.sqrt (1-z^2):ℂ) := by
    simpa only [betaSectorWeight,ofReal_exp,ofReal_div,ofReal_sub,ofReal_mul,ofReal_ofNat] using
      congrArg Complex.ofReal R
  unfold betaSectorBranchDensity
  rw [Z]
  dsimp only
  rw [W,sineBetaSlope_factor]
  simp only [ofReal_div,ofReal_mul,ofReal_add,ofReal_sub,ofReal_ofNat]

theorem betaSectorDensity_ofReal {g t : ℝ} (hg : g ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    betaSectorDensity g (t:ℂ) = (realBetaDensity g t:ℂ) := by
  let L := realBetaLeft g t
  let R := realBetaRight g t
  have g₁ : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; exact hg.2
  obtain ⟨l,lt⟩ := realBetaLeft_spec g₁ ht
  obtain ⟨r,rt⟩ := realBetaRight_spec g₁ ht
  have s := abs_lt.mp (betaStationary_abs_lt_one g)
  have l₀ : L ∈ Ioo (-1:ℝ) 1 := ⟨l.1,l.2.trans s.2⟩
  have r₀ : R ∈ Ioo (-1:ℝ) 1 := ⟨s.1.trans r.1,r.2⟩
  have F {z : ℝ} (hz : z ∈ Ioo (-1:ℝ) 1) : 0 < 2+g*(z+betaStationary g) := by
    have n : ‖(z:ℂ)‖ ≤ 2 := by
      rw [norm_real,Real.norm_eq_abs]
      exact (abs_lt.mpr hz).le.trans (by norm_num)
    have h := betaSectorFactor_re_gt hg n
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,show (2:ℂ).re = (2:ℝ) by norm_num] at h
    linarith only [h]
  have Ls : sineBetaSlope g L < 0 := by
    rw [sineBetaSlope_factor]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr l.2) (F l₀)
  have Rs : 0 < sineBetaSlope g R := by
    rw [sineBetaSlope_factor]
    exact mul_pos (sub_pos.mpr r.1) (F r₀)
  rw [betaSectorDensity,betaSectorBranchDensity_ofReal hg ht true r₀ (by exact r.1) rt,
    betaSectorBranchDensity_ofReal hg ht false l₀ (by exact l.2) lt,← ofReal_sub,
    (realBetaDensity_sine_formula g₁ ht).1,ofReal_inj]
  change Real.sqrt (1-R^2)/sineBetaSlope g R-Real.sqrt (1-L^2)/sineBetaSlope g L =
    sineBetaDensity g L+sineBetaDensity g R
  unfold sineBetaDensity sineBetaGap
  rw [abs_of_neg Ls,abs_of_pos Rs,div_neg]
  ring

end GLZ.WaveNodes
