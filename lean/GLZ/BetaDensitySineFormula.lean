module

public import GLZ.BetaRealBranches
public import GLZ.BetaNormalizedDensity

/-! The Beta density and the opposite of its derivative are expressed
in rational functions and square roots of the two real branch locations. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set

noncomputable def sineBetaGap (z : ℝ) : ℝ := 1-z^2

noncomputable def sineBetaSlope (g z : ℝ) : ℝ := 2*z-g*sineBetaGap z

noncomputable def sineBetaDensity (g z : ℝ) : ℝ :=
  Real.sqrt (sineBetaGap z)/|sineBetaSlope g z|

noncomputable def sineBetaDecay (g z : ℝ) : ℝ :=
  (2+g*z*sineBetaGap z)*Real.sqrt (sineBetaGap z)/|sineBetaSlope g z|^3

private theorem real_cos_eq_sine_gap {x : ℝ} (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    Real.sqrt (sineBetaGap (Real.sin x)) = Real.cos x := by
  have h : sineBetaGap (Real.sin x) = (Real.cos x)^2 := by
    unfold sineBetaGap
    linarith only [Real.sin_sq_add_cos_sq x]
  rw [h,Real.sqrt_sq (Real.cos_pos_of_mem_Ioo hx).le]

theorem betaDensityLeading_inv_sine (g : ℝ) :
    (betaDensityLeading g)⁻¹ =
      Real.sqrt ((g^2+2/sineBetaGap (betaStationary g))/2)*
      Real.sqrt (sineBetaGap (betaStationary g)) := by
  have S := abs_lt.mp (betaStationary_abs_lt_one g)
  have h : Real.sin (stationaryAngle g) = betaStationary g := Real.sin_arcsin S.1.le S.2.le
  rw [← h,real_cos_eq_sine_gap (stationaryAngle_spec g).1,h]
  unfold betaDensityLeading stationaryScale stationaryEta sineBetaGap
  rw [inv_inv]
  ring

private theorem beta_sine_formula {g x : ℝ} (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hS : angularSlope g x ≠ 0) :
    |angularSlope g x|⁻¹ = sineBetaDensity g (Real.sin x) ∧
      angularCurvature g x/|angularSlope g x|^3 = sineBetaDecay g (Real.sin x) := by
  let z := Real.sin x
  let c := Real.cos x
  let d := sineBetaSlope g z
  have p : 0 < c := Real.cos_pos_of_mem_Ioo hx
  have E : sineBetaGap z = c^2 := by
    unfold sineBetaGap z c
    linarith only [Real.sin_sq_add_cos_sq x]
  have S : angularSlope g x = d/c := by
    unfold angularSlope d sineBetaSlope
    rw [Real.tan_eq_sin_div_cos,E]
    change 2*(z/c)-g*c = (2*z-g*c^2)/c
    field_simp [p.ne']
  have U : d ≠ 0 := by
    intro e
    exact hS (by rw [S,e,zero_div])
  have C : angularCurvature g x = (2+g*z*c^2)/c^2 := by
    unfold angularCurvature
    change 2/c^2+g*z = _
    field_simp [p.ne']
  have A : |angularSlope g x| = |d|/c := by rw [S,abs_div,abs_of_pos p]
  change _ = sineBetaDensity g z ∧ _ = sineBetaDecay g z
  constructor
  · unfold sineBetaDensity
    rw [A,real_cos_eq_sine_gap hx,inv_div]
  · unfold sineBetaDecay
    rw [A,C,real_cos_eq_sine_gap hx,E,div_pow]
    change (2+g*z*c^2)/c^2/(|d|^3/c^3) = (2+g*z*c^2)*c/|d|^3
    field_simp [p.ne',abs_ne_zero.mpr U]

theorem realBetaDensity_sine_formula {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    realBetaDensity g t = sineBetaDensity g (realBetaLeft g t)+sineBetaDensity g (realBetaRight g t) ∧
    -deriv (realBetaDensity g) t =
      sineBetaDecay g (realBetaLeft g t)+sineBetaDecay g (realBetaRight g t) := by
  let x := betaTimeLeft g t
  let y := betaTimeRight g t
  have Z := (stationaryAngle_spec g).1
  have hx := (betaTimeLeft_spec hg ht).1
  have hy := (betaTimeRight_spec hg ht).1
  have X : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨hx.1,hx.2.trans Z.2⟩
  have Y : y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨Z.1.trans hy.1,hy.2⟩
  have xS : angularSlope g x < 0 := by
    rw [← (stationaryAngle_spec g).2.2]
    exact angularSlope_strictMono hg X Z hx.2
  have yS : 0 < angularSlope g y := by
    rw [← (stationaryAngle_spec g).2.2]
    exact angularSlope_strictMono hg Z Y hy.1
  obtain ⟨x₁,x₂⟩ := beta_sine_formula X xS.ne
  obtain ⟨y₁,y₂⟩ := beta_sine_formula Y yS.ne'
  unfold realBetaLeft realBetaRight
  constructor
  · rw [← x₁,← y₁,abs_of_neg xS,abs_of_pos yS,inv_neg]
    unfold realBetaDensity
    change (angularSlope g y)⁻¹-(angularSlope g x)⁻¹ = _
    ring
  · rw [← x₂,← y₂,abs_of_neg xS,abs_of_pos yS,(realBetaDensity_derivative hg ht).deriv]
    rw [show (-(angularSlope g x))^3 = -(angularSlope g x)^3 by ring,div_neg]
    change -(-(angularCurvature g y)/(angularSlope g y)^3+
      angularCurvature g x/(angularSlope g x)^3) = _
    ring

end GLZ.WaveNodes
