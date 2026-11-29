module

public import GLZ.BetaCenter

/-! Exact maximizer of the real logarithmic Beta profile. -/

@[expose] public section

namespace GLZ.WaveNodes

noncomputable def betaStationary (g : ℝ) : ℝ :=
  g/(1+Real.sqrt (1+g^2))

theorem betaStationary_spec (g : ℝ) :
    let z₀ := betaStationary g
    0 < 1-z₀^2 ∧ g*(1-z₀^2) = 2*z₀ ∧ betaPeak g = g*z₀+Real.log (1-z₀^2) := by
  let d := Real.sqrt (1+g^2)
  let z₀ := betaStationary g
  have d2 : d^2 = 1+g^2 := Real.sq_sqrt (by positivity)
  have dp : 0 < 1+d := by dsimp [d]; positivity
  have f : g*z₀ = d-1 := by
    dsimp only [z₀,betaStationary]
    rw [show g*(g/(1+d)) = g^2/(1+d) by ring]
    exact (eq_div_iff dp.ne').mpr (by nlinarith only [d2]) |>.symm
  have p : 1-z₀^2 = 2/(1+d) := by
    dsimp only [z₀,betaStationary]
    field_simp [dp.ne']
    nlinarith only [d2]
  have hp : 0 < 1-z₀^2 := by rw [p]; positivity
  have station : g*(1-z₀^2) = 2*z₀ := by rw [p]; dsimp only [z₀,betaStationary]; ring
  have peak : betaPeak g = g*z₀+Real.log (1-z₀^2) := by
    rw [p,Real.log_div (by norm_num : (2:ℝ) ≠ 0) dp.ne',f]
    unfold betaPeak
    change d-1+Real.log 2-Real.log (1+d) = _
    ring
  exact ⟨hp,station,peak⟩

theorem betaPeak_majorizes {g z : ℝ} (hz : z^2 < 1) :
    g*z+Real.log (1-z^2) ≤ betaPeak g := by
  let z₀ := betaStationary g
  obtain ⟨hp,station,peak⟩ := betaStationary_spec g
  have hpz : 0 < 1-z^2 := sub_pos.mpr hz
  have H := Real.log_le_sub_one_of_pos (div_pos hpz hp)
  rw [Real.log_div hpz.ne' hp.ne'] at H
  have P : 1-z₀^2 ≠ 0 := hp.ne'
  have Q : (1-z^2)/(1-z₀^2)-1 = (z₀^2-z^2)/(1-z₀^2) := by field_simp [P]; ring
  rw [Q] at H
  have E : g*(z-z₀)+(z₀^2-z^2)/(1-z₀^2) = -(z-z₀)^2/(1-z₀^2) := by
    apply (eq_div_iff hp.ne').mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne',mul_right_comm g,station]
    ring
  rw [peak]
  nlinarith only [H,E,div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (z-z₀))) hp.le]

end GLZ.WaveNodes
