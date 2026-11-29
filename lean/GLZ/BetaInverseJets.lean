module

public import GLZ.BetaCoordinateJets
public import GLZ.BetaCauchyCoefficients
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness

/-! The first and third Taylor coefficients of the modified inverse
are found by differentiating its identity with the local coordinate. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric
open scoped Topology

private theorem betaInverse_analyticAt_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    AnalyticAt ℂ (betaInverseExponential g) 0 := by
  have h := (betaCauchySeries_represents hg).hasFPowerSeriesAt.analyticAt.add
    (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0)
  apply h.congr
  apply Eventually.of_forall
  intro p
  change betaInverseExponential g p-p+p = betaInverseExponential g p
  ring

theorem betaInverseExponential_deriv_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    deriv (betaInverseExponential g) 0 = 1 := by
  rw [(betaInverseExponential_derivative hg (show ‖(0:ℂ)‖ < 3504/10000 by norm_num)).deriv,
    betaLocalInverse_zero hg,(betaLocalSlope_jets hg).2.1]
  simp

theorem second_derivative_comp_zero {f h : ℂ → ℂ}
    (f₀ : f 0 = 0) (af : AnalyticAt ℂ f 0) (ah : AnalyticAt ℂ h 0) :
    deriv (deriv (h ∘ f)) 0 = deriv (deriv h) 0*(deriv f 0)^2+deriv h 0*deriv (deriv f) 0 := by
  have T : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f₀] using af.continuousAt.tendsto
  have E : deriv (h ∘ f) =ᶠ[𝓝 (0:ℂ)] fun v => deriv h (f v)*deriv f v := by
    filter_upwards [af.eventually_analyticAt,T.eventually ah.eventually_analyticAt] with v hf hh
    exact (hh.differentiableAt.hasDerivAt.comp v hf.differentiableAt.hasDerivAt).deriv
  have H : HasDerivAt (deriv h) (deriv (deriv h) 0) (f 0) := by
    rw [f₀]
    exact ah.deriv.differentiableAt.hasDerivAt
  have D := (H.comp (0:ℂ) af.differentiableAt.hasDerivAt).mul af.deriv.differentiableAt.hasDerivAt
  have K := D.deriv
  change deriv (fun v => deriv h (f v)*deriv f v) 0 = _ at K
  rw [E.deriv_eq,K]
  simp only [Function.comp_apply,f₀]
  ring

theorem second_derivative_product_zero {f h : ℂ → ℂ}
    (af : AnalyticAt ℂ f 0) (ah : AnalyticAt ℂ h 0) :
    deriv (deriv (f*h)) 0 = deriv (deriv f) 0*h 0+
      2*deriv f 0*deriv h 0+f 0*deriv (deriv h) 0 := by
  have E : deriv (f*h) =ᶠ[𝓝 (0:ℂ)] fun v => deriv f v*h v+f v*deriv h v := by
    filter_upwards [af.eventually_analyticAt,ah.eventually_analyticAt] with v hf hh
    exact (hf.differentiableAt.hasDerivAt.mul hh.differentiableAt.hasDerivAt).deriv
  have df := af.differentiableAt.hasDerivAt
  have dh := ah.differentiableAt.hasDerivAt
  have D := (af.deriv.differentiableAt.hasDerivAt.mul dh).add (df.mul ah.deriv.differentiableAt.hasDerivAt)
  have K := D.deriv
  change deriv (fun v => deriv f v*h v+f v*deriv h v) 0 = _ at K
  rw [E.deriv_eq,K]
  ring

private theorem betaInverseExponential_deriv_three {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    let a : ℂ := (g/2:ℝ)
    let q := betaQuadraticSlope g 0
    let Q := betaQuadraticAcceleration g 0
    deriv (deriv (deriv (betaInverseExponential g))) 0 =
      a^2-3*(a-q)*q-((3/2)*Q-(3/4)*q^2) := by
  let a : ℂ := (g/2:ℝ)
  let q := betaQuadraticSlope g 0
  let Q := betaQuadraticAcceleration g 0
  let V := betaInverseExponential g
  let C := betaLocalCoordinate g
  let D := betaLocalSlope g
  let f := deriv V ∘ C
  let E (p : ℂ) := Complex.exp (a*p)
  have C₀ : C 0 = 0 := by simp [C,betaLocalCoordinate]
  have aC : AnalyticAt ℂ C 0 := by
    have H : DifferentiableOn ℂ C (ball (0:ℂ) (1/2)) := by
      intro p hp
      have h : ‖p‖ ≤ 1/2 := by simpa only [dist_zero_right] using (mem_ball.mp hp).le
      exact (betaLocalCoordinate_derivative hg h).differentiableAt.differentiableWithinAt
    exact H.analyticOnNhd isOpen_ball 0 (mem_ball_self (by norm_num))
  have aV : AnalyticAt ℂ V 0 := betaInverse_analyticAt_zero hg
  obtain ⟨aD,D₀,D₁,D₂⟩ := betaLocalSlope_jets hg
  change AnalyticAt ℂ D 0 at aD
  change D 0 = 1 at D₀
  change deriv D 0 = q at D₁
  change deriv (deriv D) 0 = (3/2)*Q-(3/4)*q^2 at D₂
  have hball : ∀ᶠ p : ℂ in 𝓝 0, ‖p‖ < 1/2 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (0:ℂ)) (by norm_num : (0:ℝ) < 1/2))]
      with p hp
    simpa only [dist_zero_right] using mem_ball.mp hp
  have DC : deriv C =ᶠ[𝓝 (0:ℂ)] D := hball.mono fun _ hp =>
    (betaLocalCoordinate_derivative hg hp.le).deriv
  have C₁ : deriv C 0 = 1 := DC.self_of_nhds.trans D₀
  have C₂ : deriv (deriv C) 0 = q := DC.deriv_eq.trans D₁
  have Tp : Tendsto C (𝓝 0) (𝓝 0) := by simpa only [C₀] using aC.continuousAt.tendsto
  have hb : ∀ᶠ p : ℂ in 𝓝 0, ‖C p‖ < 3504/10000 := by
    have H := Tp.eventually (isOpen_ball.mem_nhds
      (mem_ball_self (x := (0:ℂ)) (by norm_num : (0:ℝ) < 3504/10000)))
    filter_upwards [H] with p hp
    simpa only [dist_zero_right] using mem_ball.mp hp
  have aF : AnalyticAt ℂ f 0 := ((show AnalyticAt ℂ (deriv V) (C 0) by rw [C₀]; exact aV.deriv).comp aC)
  have I : f*D =ᶠ[𝓝 (0:ℂ)] E := by
    filter_upwards [hball,hb] with p hp hC
    obtain ⟨w,_,U⟩ := betaLocalCoordinate_inverse_exists hg hC.le
    have inv : betaLocalInverse g (C p) = p :=
      (U _ (betaLocalInverse_spec hg hC.le)).trans (U p ⟨hp,rfl⟩).symm
    have n : D p ≠ 0 := by
      intro e
      have h := betaLocalSlope_near_one hg hp.le
      change ‖D p-1‖ ≤ 71/100 at h
      rw [e,zero_sub,norm_neg,norm_one] at h
      norm_num at h
    change deriv V (C p)*D p = E p
    rw [(betaInverseExponential_derivative hg hC).deriv,inv]
    change (E p*(D p)⁻¹)*D p = E p
    rw [mul_assoc,inv_mul_cancel₀ n,mul_one]
  have e (p : ℂ) : HasDerivAt E (E p*a) p := by
    simpa only [E,id_eq,mul_one] using ((hasDerivAt_id p).const_mul a).cexp
  have E₁ : deriv E 0 = a := by rw [(e _).deriv]; simp [E]
  have E₂ : deriv (deriv E) 0 = a^2 := by
    have H : deriv E = fun p => E p*a := funext fun p => (e p).deriv
    rw [H,((e 0).mul_const a).deriv]
    simp [E,pow_two]
  have f₀ : f 0 = 1 := by
    change deriv V (C 0) = 1
    rw [C₀]
    exact betaInverseExponential_deriv_zero hg
  have f₁ : deriv f 0 = deriv (deriv V) 0 := by
    have H : HasDerivAt (deriv V) (deriv (deriv V) 0) (C 0) := by
      rw [C₀]
      exact aV.deriv.differentiableAt.hasDerivAt
    rw [(H.comp (0:ℂ) aC.differentiableAt.hasDerivAt).deriv,C₁,mul_one]
  have f₂ : deriv (deriv f) 0 =
      deriv (deriv (deriv V)) 0+deriv (deriv V) 0*q := by
    simpa only [C₁,C₂,one_pow,mul_one] using second_derivative_comp_zero C₀ aC aV.deriv
  have L := I.deriv_eq.trans E₁
  rw [(aF.differentiableAt.hasDerivAt.mul aD.differentiableAt.hasDerivAt).deriv,
    f₀,f₁,D₀,D₁,one_mul,mul_one] at L
  have V₂ : deriv (deriv V) 0 = a-q := by linear_combination L
  have M := I.deriv.deriv_eq.trans E₂
  rw [second_derivative_product_zero aF aD,f₂,f₀,f₁,D₀,D₁,D₂,V₂] at M
  change deriv (deriv (deriv V)) 0 = a^2-3*(a-q)*q-((3/2)*Q-(3/4)*q^2)
  linear_combination M

theorem betaCauchy_coefficient_eq {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) (n : ℕ) :
    (betaCauchySeries g).coeff n = iteratedDeriv n (betaInverseRemainder g) 0/n.factorial := by
  have h := (betaCauchySeries_represents hg).hasFPowerSeriesAt
  rw [h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt,FormalMultilinearSeries.coeff_ofScalars]

private theorem remainder_deriv_near_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    deriv (betaInverseRemainder g) =ᶠ[𝓝 (0:ℂ)] fun p => deriv (betaInverseExponential g) p-1 :=
  (betaInverse_analyticAt_zero hg).eventually_analyticAt.mono fun p hp =>
    (hp.differentiableAt.hasDerivAt.sub (hasDerivAt_id p)).deriv

theorem betaCauchy_coefficient_one {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    (betaCauchySeries g).coeff 1 = 0 := by
  rw [betaCauchy_coefficient_eq hg,iteratedDeriv_one,(remainder_deriv_near_zero hg).self_of_nhds]
  change (deriv (betaInverseExponential g) 0-1)/_ = 0
  rw [betaInverseExponential_deriv_zero hg,sub_self,zero_div]

theorem betaCauchy_coefficient_three {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    let b := stationarySkew g
    (betaCauchySeries g).coeff 3 = ((g^2/36+5*g*b/36+5*b^2/18:ℝ):ℂ) := by
  let V := betaInverseExponential g
  have H : deriv (deriv (betaInverseRemainder g)) =ᶠ[𝓝 (0:ℂ)] deriv (deriv V) := by
    have J : deriv (fun p => deriv V p-1) =ᶠ[𝓝 (0:ℂ)] deriv (deriv V) := by
      filter_upwards [(betaInverse_analyticAt_zero hg).deriv.eventually_analyticAt] with p hp
      exact (hp.differentiableAt.hasDerivAt.sub_const 1).deriv
    exact (remainder_deriv_near_zero hg).deriv.trans J
  have eq : iteratedDeriv 3 (betaInverseRemainder g) 0 = deriv (deriv (deriv V)) 0 := by
    change iteratedDeriv (2+1) (betaInverseRemainder g) 0 = _
    rw [iteratedDeriv_succ']
    change iteratedDeriv (1+1) (deriv (betaInverseRemainder g)) 0 = _
    rw [iteratedDeriv_succ',iteratedDeriv_one,H.deriv_eq]
  rw [betaCauchy_coefficient_eq hg,eq,betaInverseExponential_deriv_three hg]
  simp only [betaQuadraticSlope_zero,betaQuadraticAcceleration_zero]
  push_cast
  norm_num [Nat.factorial]
  ring

theorem betaCauchy_coefficient_three_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    ‖(betaCauchySeries g).coeff 3‖ ≤ g^2/6 := by
  let b := stationarySkew g
  have gp : 0 ≤ g := hg.1
  obtain ⟨bp,bg⟩ := stationarySkew_bounds hg.1
  change 0 ≤ b at bp
  change b ≤ g/2 at bg
  rw [betaCauchy_coefficient_three hg,norm_real,Real.norm_eq_abs]
  change |g^2/36+5*g*b/36+5*b^2/18| ≤ g^2/6
  rw [abs_of_nonneg (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left bg hg.1,pow_le_pow_left₀ bp bg 2]

end GLZ.WaveNodes
