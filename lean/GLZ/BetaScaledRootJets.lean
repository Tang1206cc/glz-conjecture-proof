module

public import GLZ.BetaScaledJets
public import GLZ.BetaInverseJets

/-! The scaled square root and its coordinate derivative inherit exact
jets from the elementary quadratic moments. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric
open scoped Topology

noncomputable def betaScaledRootSlope (γ : ℝ) (u : ℂ) : ℂ :=
  betaScaledRoot γ u+u*deriv (betaScaledRoot γ) u

theorem betaScaledCoordinate_hasDerivAt {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ}
    (hu : ‖u‖ ≤ 3/4) : HasDerivAt (betaScaledCoord γ) (betaScaledRootSlope γ u) u := by
  have h := (hasDerivAt_id u).mul (betaScaledRoot_analyticAt hγ hu).differentiableAt.hasDerivAt
  change HasDerivAt (betaScaledCoord γ) _ u at h
  simpa only [betaScaledRootSlope,id_eq,one_mul] using h

theorem betaScaledRootSlope_analyticAt {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ}
    (hu : ‖u‖ ≤ 3/4) : AnalyticAt ℂ (betaScaledRootSlope γ) u := by
  have H := betaScaledRoot_analyticAt hγ hu
  exact H.add (analyticAt_id.mul H.deriv)

theorem betaScaledRoot_jets {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    let a : ℂ := betaScaledLeading γ
    let q := (1-(γ:ℂ)^3)/(3*a)
    let Q := (1+(γ:ℂ)^4)/(2*a)
    deriv (betaScaledRoot γ) 0 = q/2 ∧
      deriv (deriv (betaScaledRoot γ)) 0 = Q/2-q^2/4 := by
  let R := betaScaledRoot γ
  let P := betaScaledQuadratic γ
  let a : ℂ := betaScaledLeading γ
  let q := (1-(γ:ℂ)^3)/(3*a)
  let Q := (1+(γ:ℂ)^4)/(2*a)
  have an : a ≠ 0 := ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne'
  have r₀ : R 0 = 1 := betaScaledRoot_zero γ
  have rA : AnalyticAt ℂ R 0 := betaScaledRoot_analyticAt hγ (by norm_num)
  have pA : AnalyticAt ℂ P 0 := by
    have a : DifferentiableOn ℂ P (ball (0:ℂ) 1) := by
      intro z hz
      exact (betaScaledQuadratic_differentiable hγ
        (by simpa only [mem_ball,dist_zero_right] using hz)).differentiableWithinAt
    exact (a.analyticOnNhd isOpen_ball) 0 (by simp)
  have eq : R*R = fun z => P z/a := by
    funext z
    change R z*R z = P z/a
    rw [← pow_two,betaScaledRoot_sq]
  obtain ⟨J,K⟩ := betaScaledQuadratic_jets hγ
  have p₁ : deriv (fun z => P z/a) 0 = q := by
    rw [pA.differentiableAt.hasDerivAt.div_const a |>.deriv,show deriv P 0 = _ from J]
    unfold q
    ring
  have p₂ : deriv (deriv (fun z => P z/a)) 0 = Q := by
    have e : deriv (fun z => P z/a) =ᶠ[𝓝 (0:ℂ)] fun z => deriv P z/a := by
      filter_upwards [pA.eventually_analyticAt] with z hz
      exact (hz.differentiableAt.hasDerivAt.div_const a).deriv
    rw [e.deriv_eq,pA.deriv.differentiableAt.hasDerivAt.div_const a |>.deriv,
      show deriv (deriv P) 0 = _ from K]
    unfold Q
    ring
  have d := rA.differentiableAt.hasDerivAt
  have d₁ := (d.mul d).deriv
  rw [eq,p₁,r₀] at d₁
  have b : deriv R 0 = q/2 := by linear_combination (-1/2:ℂ)*d₁
  have d₂ := second_derivative_product_zero rA rA
  rw [eq,p₂,r₀,b] at d₂
  refine ⟨b,?_⟩
  change deriv (deriv R) 0 = Q/2-q^2/4
  linear_combination (-1/2:ℂ)*d₂

theorem betaScaledRootSlope_jets {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    let a : ℂ := betaScaledLeading γ
    let q := (1-(γ:ℂ)^3)/(3*a)
    let Q := (1+(γ:ℂ)^4)/(2*a)
    betaScaledRootSlope γ 0 = 1 ∧ deriv (betaScaledRootSlope γ) 0 = q ∧
      deriv (deriv (betaScaledRootSlope γ)) 0 = (3/2)*Q-(3/4)*q^2 := by
  let R := betaScaledRoot γ
  let D := betaScaledRootSlope γ
  let a : ℂ := betaScaledLeading γ
  let q := (1-(γ:ℂ)^3)/(3*a)
  let Q := (1+(γ:ℂ)^4)/(2*a)
  have rA : AnalyticAt ℂ R 0 := betaScaledRoot_analyticAt hγ (by norm_num)
  have T : AnalyticAt ℂ ((id : ℂ → ℂ)*deriv R) 0 := analyticAt_id.mul rA.deriv
  obtain ⟨b,c⟩ := betaScaledRoot_jets hγ
  change deriv R 0 = q/2 at b
  change deriv (deriv R) 0 = Q/2-q^2/4 at c
  have d₀ : D 0 = 1 := by unfold D betaScaledRootSlope; rw [zero_mul,add_zero,betaScaledRoot_zero]
  have d₁ : deriv D 0 = q := by
    have e := rA.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id (0:ℂ)).mul rA.deriv.differentiableAt.hasDerivAt)
    change HasDerivAt D _ 0 at e
    rw [e.deriv]
    simp only [id_eq,one_mul,zero_mul,add_zero,b]
    ring
  have ev : deriv D =ᶠ[𝓝 (0:ℂ)] fun z => deriv R z+deriv ((id : ℂ → ℂ)*deriv R) z := by
    filter_upwards [rA.eventually_analyticAt,T.eventually_analyticAt] with z r t
    exact (r.differentiableAt.hasDerivAt.add t.differentiableAt.hasDerivAt).deriv
  have h := (rA.deriv.differentiableAt.hasDerivAt.add T.deriv.differentiableAt.hasDerivAt).deriv
  change deriv (fun z => deriv R z+deriv ((id : ℂ → ℂ)*deriv R) z) 0 = _ at h
  rw [second_derivative_product_zero analyticAt_id rA.deriv] at h
  have id₂ : deriv (deriv (id : ℂ → ℂ)) 0 = 0 := by
    rw [show deriv (id : ℂ → ℂ) = fun _ => 1 from funext deriv_id,deriv_const]
  simp only [deriv_id,id₂,id_eq,zero_mul,zero_add,add_zero] at h
  refine ⟨d₀,d₁,?_⟩
  change deriv (deriv D) 0 = (3/2)*Q-(3/4)*q^2
  rw [ev.deriv_eq,h,c]
  ring

end GLZ.WaveNodes
