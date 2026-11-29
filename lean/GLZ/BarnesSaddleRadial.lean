module

public import GLZ.BarnesSaddleRotation
public import GLZ.BarnesGaussianNormalized
public import GLZ.RadialHalfPower
public import GLZ.GammaRadialTail

/-! Removing the exact complex Gaussian exposes a positive Gamma
weight and the same half-order phase as the Beta integral. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation GLZ.AlternatingPoisson GLZ.Binet

noncomputable def barnesMainRadialConstant (a r : ℝ) : ℝ :=
  Real.sqrt a*Real.sqrt (2*Real.pi)*(barnesCurvature (1+a) (Real.sqrt (a*r)))^(-(1/2):ℝ)

theorem barnesMainRadialConstant_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < barnesMainRadialConstant a r := by
  unfold barnesMainRadialConstant barnesCurvature
  positivity

noncomputable def barnesMainRadialAmplitude (a r t : ℝ) : ℂ :=
  let w := leftBetaRay (clock a r) t
  scaleStirling 1 a w*barnesPeriodic a w*barnesGaussianNormalized (1+a) (Real.sqrt (a*r)) w

theorem barnesMain_radial {N : ℕ} (hN : 2 ≤ N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hh : 0 < clock a r) :
    let h := clock a r
    let z := leftBetaRay h 1
    let ρ := betaClockNorm h
    let F (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*barnesMainRadialAmplitude a r t
    IntegrableOn F (Ioi 0) ∧
      rotatedLaplace (barnesSaddleAmplitude a r) N (frequency h 0) z =
        ((barnesMainRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z*(∫ t in Ioi (0:ℝ), F t) := by
  let h := clock a r
  let z := leftBetaRay h 1
  let ρ := betaClockNorm h
  let B := 1+a
  let Y := Real.sqrt (a*r)
  let A := barnesCurvature B Y
  let P := ((barnesMainRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z
  let F (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*barnesMainRadialAmplitude a r t
  let G := rotatedIntegrand (barnesSaddleAmplitude a r) N (frequency h 0) z
  have ap := zero_lt_one.trans ha
  have Yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have Ap : 0 < A := by unfold A barnesCurvature; positivity
  have ρp : 0 < ρ := betaClockNorm_pos h
  have pn : P ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (barnesMainRadialConstant_pos ap hr).ne') (Complex.exp_ne_zero _)
  have H : EqOn (fun t => z^(N+1)*G t) (fun t => P*F t) (Ioi (0:ℝ)) := by
    intro t (ht : 0 < t)
    let w := leftBetaRay h t
    have wp : 0 < w.re := by
      rw [show w.re = h*t/ρ from (leftBetaRay_parts h t).1]
      exact div_pos (mul_pos hh ht) ρp
    have e : z*(t:ℂ) = w := leftBetaRay_mul_real h t
    have J := radial_half_power_eq (norm_leftBetaRay (H := h) (show (0:ℝ) ≤ 1 by norm_num)) Ap ht N
    change z^(N+1)*(t:ℂ)^N/(((A:ℂ)*(z*(t:ℂ)))^(1/2:ℂ)) =
      ((A^(-(1/2):ℝ)*t^(shape N-1):ℝ):ℂ)*halfPowerCarrier N z at J
    rw [e] at J
    change z^(N+1)*G t = P*F t
    unfold G rotatedIntegrand
    rw [leftBetaRay_carrier,← ofReal_neg,← ofReal_mul,← ofReal_exp,e]
    unfold barnesSaddleAmplitude
    rw [barnesSaddleBoundary_eq B Yp wp,barnesSaddleIntegral_eq_gaussianNormalized B Yp wp]
    unfold P F barnesMainRadialConstant barnesMainRadialAmplitude gammaRadialWeight
    simp only [ofReal_mul,neg_mul]
    change z^(N+1)*((t:ℂ)^N*(Real.exp (-(ρ*t)):ℂ)*
      ((Real.sqrt a:ℂ)*scaleStirling 1 a w*barnesPeriodic a w*
        ((Real.sqrt (2*Real.pi):ℂ)/((A:ℂ)*w)^(1/2:ℂ)*barnesGaussianNormalized B Y w))) = _
    rw [show z^(N+1)*((t:ℂ)^N*(Real.exp (-(ρ*t)):ℂ)*
        ((Real.sqrt a:ℂ)*scaleStirling 1 a w*barnesPeriodic a w*
          ((Real.sqrt (2*Real.pi):ℂ)/((A:ℂ)*w)^(1/2:ℂ)*barnesGaussianNormalized B Y w))) =
        (z^(N+1)*(t:ℂ)^N/((A:ℂ)*w)^(1/2:ℂ))*
          ((Real.exp (-(ρ*t)):ℂ)*(Real.sqrt a:ℂ)*scaleStirling 1 a w*barnesPeriodic a w*
            (Real.sqrt (2*Real.pi):ℂ)*barnesGaussianNormalized B Y w) by ring,J,ofReal_mul]
    ring
  have iG : IntegrableOn G (Ioi 0) := barnesSaddleIntegrand_integrable ha hr hh hN
  have iZG : IntegrableOn (fun t => z^(N+1)*G t) (Ioi 0) := iG.const_mul _
  have iPF := iZG.congr_fun H measurableSet_Ioi
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr pn) F).mp iPF
  · change z^(N+1)*(∫ t in Ioi (0:ℝ), G t) = P*(∫ t in Ioi (0:ℝ), F t)
    rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi H

end GLZ.WaveNodes
