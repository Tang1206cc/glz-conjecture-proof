module

public import GLZ.PositiveAiryCoverage
public import GLZ.SaddleMomentSign
public import GLZ.PositiveKernel
public import GLZ.ReflectionPhase

/-! The quantized saddle probes complete the positive root family
past the four turning-point intervals. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

theorem positive_saddle_probe_sign {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c)
    {j : ℕ} (hj : 5 ≤ j) (hjN : j < N/2) :
    let s := sigma c
    let T := turnIntegral s
    0 < (-1:ℝ)^j*(pencil N c).eval (physical c (saddleAngle T s (saddleTarget N j))) := by
  obtain ⟨a,ha,rfl⟩ := spectral_parameter_exists hc
  let c := a/(a-1)^2
  let s := sigma c
  let T := turnIntegral s
  let A := a-1
  let B := 1-a⁻¹
  let β := saddleAngle T s (saddleTarget N j)
  let v := Real.cos β
  let b := exteriorScale A B v
  have hs : s ∈ Ioo (0:ℝ) 1 := sigma_mem hc
  have Tp : 0 < T := turnIntegral_pos hs
  have TU : T ≤ 614/1000 := turnIntegral_le_614 hs
  obtain ⟨hβ,P⟩ : β ∈ Ioo (0:ℝ) (Real.pi/2) ∧ phase T s β = saddleTarget N j :=
    saddleAngle_spec Tp hs.1.le (saddleTarget_mem (by omega) hjN)
  have vp : v ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1,Real.pi_pos],hβ.2⟩,?_⟩
    have H := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show β ∈ Icc 0 Real.pi from ⟨hβ.1.le,by linarith only [hβ.2,Real.pi_pos]⟩) hβ.1
    simpa only [Real.cos_zero] using H
  obtain ⟨bp,eqphysical⟩ : 0 < b ∧ physical c β = c/b^2 := physical_eq_exterior ha hβ
  obtain ⟨Bp,BA⟩ : 0 < B ∧ B < A := reflection_parameters_ordered ha
  have Ap := Bp.trans BA
  have nv : reflectionNu A B b = v := reflectionNu_exteriorScale (add_pos Ap Bp).ne' v
  have sE : spectralContrast A B = s := (sigma_eq_spectralContrast ha).symm
  have W : reflectionClock A B b = width T s v := by
    rw [reflectionClock_eq_width Ap Bp bp,sE,nv,← turnIntegral_eq_turnWidth hs]
  have phaseEq : (saddleValue (reflectionClock A B b) β).arg = phase T s β := by
    rw [W]
    rfl
  have phaseScale : 23 ≤ saddleLambda (reflectionClock A B b) ((N:ℝ)+1) β := by
    rw [W]
    exact saddleClock_lambda_lower hN hj Tp.le TU ⟨hs.1.le,hs.2.le⟩ hβ P
  have W₂ : reflectionClock A B b ≤ 2 := by
    rw [W]
    exact (width_upper_bounds Tp.le TU ⟨hs.1.le,hs.2.le⟩ ⟨vp.1,vp.2.le⟩).1
  have gap : Real.pi/4 < (saddleValue (reflectionClock A B b) β).arg → Real.pi/2 ≤ reflectionShift A b := by
    rw [phaseEq]
    intro h
    have l := saddleCosine_gt_quarter_of_phase Tp.le TU ⟨hs.1.le,hs.2.le⟩ hβ h.le
    have ab : v ≤ A*b := by
      unfold b exteriorScale
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (add_pos Ap Bp)).mpr (by nlinarith only [mul_nonneg vp.1.le (sub_nonneg.mpr BA.le)])
    have k : 1/4 < A*b := l.trans_le ab
    unfold reflectionShift
    nlinarith only [mul_lt_mul_of_pos_left k Real.pi_pos]
  have S := schlafli_saddleProbe_sign Bp BA bp hβ nv hN hjN.le (phaseEq.trans P) phaseScale W₂ gap
  have nU : reflectionNu A B b < 1 := nv.symm ▸ vp.2
  have H := pencil_eq_schlafli_projection ha bp nU (N/2) (e := N%2) (by omega) (by omega)
  rw [show 2*(N/2)+N%2 = N by omega] at H
  have one : 1 < turn c := by unfold turn; exact lt_add_of_pos_right 1 (by positivity : 0 < 1/(4*c))
  have bx : 1 < c/b^2 := one.trans (exterior_point_beyond_turn ha bp nU)
  let D := (b^2/c)^2*(c/b^2-1)^(2*N+1)
  have Dp : 0 < D := mul_pos (pow_pos (div_pos (pow_pos bp _) hc) _) (pow_pos (sub_pos.mpr bx) _)
  change (pencil N c).eval (c/b^2)/D = b^N*reflectionConstant A B b*(schlafliMoment A B b N).im at H
  have E := (div_eq_iff Dp.ne').mp H
  change 0 < (-1:ℝ)^j*(pencil N c).eval (physical c β)
  rw [eqphysical,E]
  have sign : 0 < (b^N*reflectionConstant A B b*D)*((-1:ℝ)^j*(schlafliMoment A B b N).im) :=
    mul_pos (mul_pos (mul_pos (pow_pos bp _) (reflectionConstant_pos Ap Bp bp)) Dp) S
  convert sign using 1
  ring

theorem positive_roots_beyond_turn {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ root : Fin (N/2) → ℝ, Function.Injective root ∧
      ∀ j, turn c < root j ∧ (pencil N c).eval (root j) = 0 :=
  positive_roots_of_saddle_probe_signs hN hc (fun _ hj hjN => positive_saddle_probe_sign hN hc hj hjN)

end GLZ.PositivePhase
