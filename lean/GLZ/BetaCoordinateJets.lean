module

public import GLZ.BetaLocalInverse
public import GLZ.BetaQuadraticJets
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The Jacobian of the local Beta coordinate has explicit derivatives
at zero, which control the leading odd coefficient of the inverse. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric
open scoped Topology

private noncomputable def betaSquareRootSlope (g : ℝ) (w : ℂ) : ℂ :=
  betaQuadraticSlope g w/(2*betaSquareRoot g w)

private noncomputable def betaSquareRootCurvature (g : ℝ) (w : ℂ) : ℂ :=
  (betaQuadraticAcceleration g w*(2*betaSquareRoot g w)-
    betaQuadraticSlope g w*(2*betaSquareRootSlope g w))/(2*betaSquareRoot g w)^2

private theorem squareRootSlope_deriv {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    HasDerivAt (betaSquareRootSlope g) (betaSquareRootCurvature g w) w := by
  have nz : betaSquareRoot g w ≠ 0 := by
    intro e
    have h := (betaSquareRoot_bounds hg hw).1
    rw [e,zero_re] at h
    norm_num at h
  exact (betaQuadraticSlope_deriv g w).div
    ((betaSquareRoot_derivative hg hw).const_mul 2) (mul_ne_zero (by norm_num) nz)

private theorem betaSquareRoot_zero (g : ℝ) : betaSquareRoot g 0 = 1 := by
  rw [betaSquareRoot,betaQuadraticFactor_zero,Complex.one_cpow]

theorem betaLocalSlope_jets {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    AnalyticAt ℂ (betaLocalSlope g) 0 ∧ betaLocalSlope g 0 = 1 ∧
    deriv (betaLocalSlope g) 0 = betaQuadraticSlope g 0 ∧
    deriv (deriv (betaLocalSlope g)) 0 =
      (3/2)*betaQuadraticAcceleration g 0-(3/4)*(betaQuadraticSlope g 0)^2 := by
  let S := betaSquareRoot g
  let F := betaSquareRootSlope g
  let J := betaSquareRootCurvature g
  let Q (w : ℂ) := 2*F w+w*J w
  have sz : S 0 = 1 := betaSquareRoot_zero g
  have ball₀ : (0:ℂ) ∈ ball (0:ℂ) (1/2) := mem_ball_self (by norm_num)
  have hball : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ ≤ 1/2 := by
    filter_upwards [isOpen_ball.mem_nhds ball₀] with w hw
    simpa only [dist_zero_right] using (mem_ball.mp hw).le
  have aS : AnalyticAt ℂ S 0 := by
    have D : DifferentiableOn ℂ S (ball 0 (1/2)) := by
      intro w hw
      have b : ‖w‖ ≤ 1/2 := by simpa only [dist_zero_right] using (mem_ball.mp hw).le
      exact (betaSquareRoot_derivative hg b).differentiableAt.differentiableWithinAt
    exact D.analyticOnNhd isOpen_ball 0 ball₀
  have EF : deriv S =ᶠ[𝓝 (0:ℂ)] F := by
    filter_upwards [hball] with w hw
    exact (betaSquareRoot_derivative hg hw).deriv
  have EJ : deriv F =ᶠ[𝓝 (0:ℂ)] J := by
    filter_upwards [hball] with w hw
    exact (squareRootSlope_deriv hg hw).deriv
  have aF : AnalyticAt ℂ F 0 := aS.deriv.congr EF
  have aJ : AnalyticAt ℂ J 0 := aF.deriv.congr EJ
  have dD {w : ℂ} (hw : ‖w‖ ≤ 1/2) : HasDerivAt (betaLocalSlope g) (Q w) w := by
    have H : HasDerivAt S (F w) w := betaSquareRoot_derivative hg hw
    have K : HasDerivAt F (J w) w := squareRootSlope_deriv hg hw
    have T := H.add ((hasDerivAt_id w).mul K)
    change HasDerivAt (betaLocalSlope g) _ w at T
    convert T using 1
    simp only [Q,id_eq,one_mul]
    ring
  have U : deriv (betaLocalSlope g) =ᶠ[𝓝 (0:ℂ)] Q := by
    filter_upwards [hball] with w hw
    exact (dD hw).deriv
  have dQ : HasDerivAt Q (3*J 0) 0 := by
    have T := ((squareRootSlope_deriv hg (show ‖(0:ℂ)‖ ≤ 1/2 by norm_num)).const_mul 2).add
      ((hasDerivAt_id (0:ℂ)).mul aJ.differentiableAt.hasDerivAt)
    change HasDerivAt Q _ 0 at T
    convert T using 1
    simp only [id_eq,one_mul,zero_mul,add_zero]
    ring
  have aD : AnalyticAt ℂ (betaLocalSlope g) 0 := aS.add (analyticAt_id.mul aF)
  refine ⟨aD,by simp only [betaLocalSlope,show betaSquareRoot g 0 = 1 from sz,zero_mul,add_zero],?_,?_⟩
  · rw [U.self_of_nhds]
    unfold Q
    simp only [zero_mul,add_zero,F,betaSquareRootSlope,show betaSquareRoot g 0 = 1 from sz,mul_one]
    ring
  · rw [(dQ.congr_of_eventuallyEq U).deriv]
    unfold J betaSquareRootCurvature betaSquareRootSlope
    rw [show betaSquareRoot g 0 = 1 from sz]
    ring

theorem betaLocalInverse_zero {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    betaLocalInverse g 0 = 0 := by
  obtain ⟨w,_,H⟩ := betaLocalCoordinate_inverse_exists hg
    (show ‖(0:ℂ)‖ ≤ 3504/10000 by norm_num)
  have z : ‖(0:ℂ)‖ < 1/2 ∧ betaLocalCoordinate g 0 = 0 := by
    simp [betaLocalCoordinate]
  exact (H _ (betaLocalInverse_spec hg (by norm_num))).trans (H 0 z).symm

end GLZ.WaveNodes
