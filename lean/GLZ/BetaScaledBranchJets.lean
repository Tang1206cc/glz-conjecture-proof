module

public import GLZ.BetaScaledRootJets
public import GLZ.BetaScaledDensity

/-! Composing the inverse density with its local coordinate exposes the
exact quadratic coefficient needed by the Laplace remainder estimate. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric Filter
open scoped Topology

theorem betaScaledDensityBranch_second {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    let A : ℂ := betaScaledLeading γ
    let s := ((1-γ:ℝ):ℂ)/2
    let q := (1-(γ:ℂ)^3)/(3*A)
    let Q := (1+(γ:ℂ)^4)/(2*A)
    deriv (deriv (betaScaledDensityBranch γ)) 0 =
      A+s^2-3*(s-q)*q-((3/2)*Q-(3/4)*q^2) := by
  let A : ℂ := betaScaledLeading γ
  let z : ℂ := (1-γ:ℝ)
  let s := z/2
  let q := (1-(γ:ℂ)^3)/(3*A)
  let Q := (1+(γ:ℂ)^4)/(2*A)
  let M := betaScaledDensityBranch γ
  let U := betaScaledInverse γ
  let C := betaScaledCoord γ
  let D := betaScaledRootSlope γ
  let P := betaScaledQuadratic γ
  let K (v : ℂ) := (v^2*P v+z*v)/2
  let E := Complex.exp ∘ K
  let f := M ∘ C
  have Ap : A ≠ 0 := ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne'
  have C₀ : C 0 = 0 := by simp only [C,betaScaledCoord,zero_mul]
  have aC : AnalyticAt ℂ C 0 := betaScaledCoord_analyticAt hγ (by norm_num)
  have aM : AnalyticAt ℂ M 0 := betaScaledDensityBranch_analytic hγ (by norm_num)
  have aD : AnalyticAt ℂ D 0 := betaScaledRootSlope_analyticAt hγ (by norm_num)
  obtain ⟨D₀,D₁,D₂⟩ := betaScaledRootSlope_jets hγ
  change D 0 = 1 at D₀
  change deriv D 0 = q at D₁
  change deriv (deriv D) 0 = (3/2)*Q-(3/4)*q^2 at D₂
  have aF : AnalyticAt ℂ f 0 := by
    have h : AnalyticAt ℂ M (C 0) := by rwa [C₀]
    exact h.comp aC
  have band : ∀ᶠ v : ℂ in 𝓝 0, ‖v‖ < 3/4 := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 3/4)] with v hv
    simpa only [mem_ball,dist_zero_right] using hv
  have DC : deriv C =ᶠ[𝓝 (0:ℂ)] D := band.mono fun _ hv => (betaScaledCoordinate_hasDerivAt hγ hv.le).deriv
  have C₁ : deriv C 0 = 1 := DC.self_of_nhds.trans D₀
  have C₂ : deriv (deriv C) 0 = q := DC.deriv_eq.trans D₁
  have cp : Tendsto C (𝓝 (0:ℂ)) (𝓝 0) := by simpa only [C₀] using aC.continuousAt.tendsto
  have small : ∀ᶠ v in 𝓝 (0:ℂ), ‖C v‖ < 3/5 := by
    have h := cp.eventually (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 3/5))
    simpa only [mem_ball,dist_zero_right] using h
  have I : f*D =ᶠ[𝓝 (0:ℂ)] E := by
    filter_upwards [band,small] with v hv hc
    have g := betaScaledInverse_spec hγ hc.le
    have inv : U (C v) = v := (betaScaledCoord_inverse_exists hγ hc.le).unique
      ⟨g.1.le,g.2⟩ ⟨hv.le,rfl⟩
    have Dv : deriv C v = D v := (betaScaledCoordinate_hasDerivAt hγ hv.le).deriv
    have n : D v ≠ 0 := by
      rw [← Dv]
      exact betaScaledCoord_deriv_ne hγ hv.le
    have t : A*(C v)^2 = v^2*P v := by
      have w : ‖v‖ < 1 := hv.trans (by norm_num)
      rw [show (C v)^2 = _ from betaScaledCoord_sq hγ w,mul_div_cancel₀ _ Ap,
        betaScaledTime_as_quadratic hγ w]
    have du : deriv U (C v) = (deriv C (U (C v)))⁻¹ := (betaScaledInverse_deriv hγ hc).deriv
    change deriv U (C v)*Complex.exp ((A*(C v)^2+z*U (C v))/2)*D v = E v
    rw [du,inv,Dv,t]
    calc
      _ = Complex.exp ((v^2*P v+z*v)/2)*((D v)⁻¹*D v) := by ring
      _ = E v := by rw [inv_mul_cancel₀ n,mul_one]; rfl
  have aP : AnalyticAt ℂ P 0 := by
    have a : DifferentiableOn ℂ P (ball (0:ℂ) 1) := by
      intro v hv
      exact (betaScaledQuadratic_differentiable hγ
        (by simpa only [mem_ball,dist_zero_right] using hv)).differentiableWithinAt
    exact (a.analyticOnNhd isOpen_ball) 0 (by simp)
  let V (v : ℂ) := v^2
  have aV : AnalyticAt ℂ V 0 := analyticAt_id.pow 2
  have aK : AnalyticAt ℂ K 0 := ((aV.mul aP).add (analyticAt_const.mul analyticAt_id)).div
    analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
  have k₀ : K 0 = 0 := by simp [K]
  have vD (v : ℂ) : HasDerivAt V (2*v) v := by
    change HasDerivAt ((id : ℂ → ℂ)^2) (2*v) v
    simpa only [id_eq,Nat.cast_ofNat,show (2-1:ℕ) = 1 by decide,pow_one,mul_one] using (hasDerivAt_id v).pow 2
  have k₁ : deriv K 0 = s := by
    have h := (((vD 0).mul aP.differentiableAt.hasDerivAt).add ((hasDerivAt_id (0:ℂ)).const_mul z)).div_const 2
    change HasDerivAt K _ 0 at h
    rw [h.deriv]
    simp only [V,s,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,zero_add,mul_one]
  have k₂ : deriv (deriv K) 0 = A := by
    have ev : deriv K =ᶠ[𝓝 (0:ℂ)] fun v => (deriv (V*P) v+z)/2 := by
      filter_upwards [(aV.mul aP).eventually_analyticAt] with v hv
      have d := (hv.differentiableAt.hasDerivAt.add ((hasDerivAt_id v).const_mul z)).div_const 2
      change HasDerivAt K _ v at d
      simpa only [mul_one] using d.deriv
    rw [ev.deriv_eq,(((aV.mul aP).deriv.differentiableAt.hasDerivAt).add_const z |>.div_const 2).deriv,
      second_derivative_product_zero aV aP]
    have v₁ : deriv V 0 = 0 := by rw [(vD 0).deriv,mul_zero]
    have v₂ : deriv (deriv V) 0 = 2 := by
      rw [show deriv V = fun v => 2*v from funext (fun v => (vD v).deriv)]
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (0:ℂ)).const_mul (2:ℂ)).deriv
    rw [v₁,v₂,show P 0 = A from betaScaledQuadratic_zero γ]
    unfold V
    ring
  have E₁ : deriv E 0 = s := by
    have h := aK.differentiableAt.hasDerivAt.cexp
    change HasDerivAt E _ 0 at h
    rw [h.deriv,k₀,Complex.exp_zero,one_mul,k₁]
  have E₂ : deriv (deriv E) 0 = A+s^2 := by
    have h := second_derivative_comp_zero k₀ aK (analyticAt_cexp (z := 0))
    simp only [Complex.deriv_exp,k₁,k₂,Complex.exp_zero,one_mul] at h
    exact h.trans (add_comm _ _)
  have f₀ : f 0 = 1 := by
    change M (C 0) = 1
    rw [C₀]
    simp only [M,betaScaledDensityBranch,betaScaledInverse_deriv_at_zero hγ,betaScaledInverse_zero hγ,
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,zero_div,Complex.exp_zero,one_mul]
  have f₁ : deriv f 0 = deriv M 0 := by
    have h : HasDerivAt M (deriv M 0) (C 0) := by rw [C₀]; exact aM.differentiableAt.hasDerivAt
    rw [(h.comp (0:ℂ) aC.differentiableAt.hasDerivAt).deriv,C₁,mul_one]
  have f₂ : deriv (deriv f) 0 = deriv (deriv M) 0 + deriv M 0*q := by
    simpa only [C₁,C₂,one_pow,mul_one] using second_derivative_comp_zero C₀ aC aM
  have h₁ := I.deriv_eq.trans E₁
  rw [(aF.differentiableAt.hasDerivAt.mul aD.differentiableAt.hasDerivAt).deriv,
    f₀,f₁,D₀,D₁,one_mul,mul_one] at h₁
  have m₁ : deriv M 0 = s-q := by linear_combination h₁
  have h₂ := I.deriv.deriv_eq.trans E₂
  rw [second_derivative_product_zero aF aD,f₂,f₀,f₁,D₀,D₁,D₂,m₁] at h₂
  change deriv (deriv M) 0 = A+s^2-3*(s-q)*q-((3/2)*Q-(3/4)*q^2)
  linear_combination h₂

end GLZ.WaveNodes
