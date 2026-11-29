module

public import GLZ.SaddleLocalInverse
import Mathlib.Analysis.Complex.Schwarz

/-! The paired Jacobian has an even analytic error. Schwarz's lemma
bounds it quadratically using the uniform inverse disk. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Metric Filter
open scoped Topology Asymptotics

private theorem saddleLocalInverse_zero {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleLocalInverse β 0 = 0 := by
  have hp : ‖(0:ℂ)‖ ≤ 19/25 := by norm_num
  exact (saddleCoordinate_inverse_exists hβ hp).unique
    (saddleLocalInverse_spec hβ hp) ⟨by norm_num,by simp [saddleCoordinate]⟩

theorem saddleInverse_pair_error {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 1/2) :
    ‖(deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1‖ ≤ 8*‖p‖^2 := by
  let R (z : ℂ) := saddleLocalInverse β z-z
  let E (z : ℂ) := (deriv R z+deriv R (-z))/2
  let S := ball (0:ℂ) (19/25)
  let T := ball (0:ℂ) (51/100)
  have DR {z : ℂ} (hz : ‖z‖ < 19/25) : HasDerivAt R (deriv (saddleLocalInverse β) z-1) z :=
    (saddleLocalInverse_deriv hβ hz).differentiableAt.hasDerivAt.sub (hasDerivAt_id z)
  have A : AnalyticOnNhd ℂ R S := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z hz
    exact (DR (by simpa only [S,mem_ball,dist_zero_right] using hz)).differentiableAt.differentiableWithinAt
  have D {z : ℂ} (hz : z ∈ S) : DifferentiableAt ℂ (deriv R) z := (A.deriv z hz).differentiableAt
  have K (z : ℂ) (hz : z ∈ T) : ‖deriv R z‖ ≤ 46/25 := by
    have zp : ‖z‖ < 51/100 := by simpa only [T,mem_ball,dist_zero_right] using hz
    have cp (w : ℂ) (hw : w ∈ ball z (1/4)) : ‖w‖ < 19/25 := by
      have e := norm_add_le (w-z) z
      rw [sub_add_cancel] at e
      have f : ‖w-z‖ < 1/4 := by simpa only [mem_ball_iff_norm] using hw
      linarith only [e,f,zp]
    have f : DifferentiableOn ℂ R (ball z (1/4)) :=
      fun w hw => (DR (cp w hw)).differentiableAt.differentiableWithinAt
    have m : MapsTo R (ball z (1/4)) (closedBall (R z) (46/100)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      have p₁ := norm_saddleLocalInverse_sub hβ (cp w hw).le
      have p₂ := norm_saddleLocalInverse_sub hβ (zp.le.trans (by norm_num : (51/100:ℝ) ≤ 19/25))
      linarith only [norm_sub_le (R w) (R z),p₁,p₂]
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball f m (by norm_num)).trans_eq (by norm_num)
  have sub (z : ℂ) (hz : z ∈ T) : z ∈ S ∧ -z ∈ S ∧ -z ∈ T := by
    have q : ‖z‖ < 51/100 := by simpa only [T,mem_ball,dist_zero_right] using hz
    have l : ‖z‖ < 19/25 := q.trans (by norm_num)
    simpa only [S,T,mem_ball,dist_zero_right,norm_neg] using And.intro l (And.intro l q)
  have dE : DifferentiableOn ℂ E T := by
    intro z hz
    obtain ⟨p₁,p₂,_⟩ := sub z hz
    exact (((D p₁).add ((D p₂).comp z (differentiableAt_id.neg))).div_const 2).differentiableWithinAt
  have R₀ : deriv R 0 = 0 := by
    have e := (saddleLocalInverse_deriv hβ (p := 0) (by norm_num)).deriv
    rw [saddleLocalInverse_zero hβ,saddleCoordinateSlope,saddleSquareRoot,saddleQuadratic_zero,
      Complex.one_cpow,zero_mul,add_zero,inv_one] at e
    rw [(DR (z := 0) (by norm_num)).deriv,e,sub_self]
  have E₀ : E 0 = 0 := by simp only [E,neg_zero,R₀,add_zero,zero_div]
  have mE : MapsTo E T (closedBall (E 0) (46/25)) := by
    intro z hz
    have L := norm_add_le (deriv R z) (deriv R (-z))
    rw [mem_closedBall,dist_eq_norm,E₀,sub_zero]
    unfold E
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [L,K z hz,K (-z) (sub z hz).2.2]
  have ds : HasDerivAt (deriv R) (deriv (deriv R) 0) 0 :=
    (D (by simp [S])).hasDerivAt
  have d₀ : HasDerivAt E 0 0 := by
    have dn : HasDerivAt (deriv R) (deriv (deriv R) 0) (-id (0:ℂ)) := by simpa using ds
    have G := ds.add (dn.comp 0 ((hasDerivAt_id (0:ℂ)).neg))
    convert G.div_const (2:ℂ) using 1
    · funext z
      simp only [E,Pi.add_apply,Function.comp_apply,div_eq_mul_inv,one_div]
    · ring
  have o : (fun z => E z-E 0) =o[𝓝 0] (fun z : ℂ => ‖z-0‖^1) := by
    simpa only [smul_zero,sub_zero,pow_one] using d₀.isLittleO.norm_right
  have pm : p ∈ T := by simpa only [T,mem_ball,dist_zero_right] using hp.trans_lt (by norm_num)
  have b := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO dE mE o pm
  rw [dist_eq_norm,dist_zero_right,E₀,sub_zero] at b
  have p₀ : ‖p‖ < 19/25 := hp.trans_lt (by norm_num)
  have p₁ : ‖-p‖ < 19/25 := by simpa only [norm_neg] using p₀
  have H : (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1 = E p := by
    unfold E
    rw [(DR p₀).deriv,(DR p₁).deriv]
    ring
  rw [H]
  exact b.trans (by norm_num [div_pow]; nlinarith only [sq_nonneg ‖p‖])

end GLZ.PositivePhase
