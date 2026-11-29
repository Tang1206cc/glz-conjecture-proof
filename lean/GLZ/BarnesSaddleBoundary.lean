module

public import GLZ.BarnesSaddleIntegral
public import GLZ.LaplaceTailBoundary
public import GLZ.ParametricHolomorphic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A convergent boundary representation supplies a uniform bound on the
Barnes saddle integral up to the imaginary axis. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def barnesActionSlope (B Y u : ℝ) : ℝ :=
  barnesCurvature B Y*Real.sinh u+B*(Real.cosh u-1)

noncomputable def barnesActionSecond (B Y u : ℝ) : ℝ :=
  barnesCurvature B Y*Real.cosh u+B*Real.sinh u

theorem barnesAction_deriv (B Y u : ℝ) :
    HasDerivAt (barnesAction B Y) (barnesActionSlope B Y u) u := by
  exact (((Real.hasDerivAt_cosh u).sub_const 1).const_mul _).add
    (((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).const_mul _)

theorem barnesActionSlope_deriv (B Y u : ℝ) :
    HasDerivAt (barnesActionSlope B Y) (barnesActionSecond B Y u) u := by
  exact ((Real.hasDerivAt_sinh u).const_mul _).add (((Real.hasDerivAt_cosh u).sub_const 1).const_mul _)

private theorem barnesActionSecond_lower (B : ℝ) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    2*Y ≤ barnesActionSecond B Y u := by
  have k : 2*Y*Real.sinh (barnesCenter B Y) = B := by
    rw [barnesCenter,Real.sinh_arsinh]
    field_simp [hY.ne']
  have e := mul_le_mul_of_nonneg_left (Real.one_le_cosh (barnesCenter B Y+u)) (show 0 ≤ 2*Y by positivity)
  rw [Real.cosh_add,mul_add,← mul_assoc,← mul_assoc,barnesCenter_cosh B hY,k,mul_one] at e
  exact e

private theorem barnesActionSlope_lower (B : ℝ) {Y : ℝ} (hY : 0 < Y) {u : ℝ} (hu : 0 ≤ u) :
    2*Y*u ≤ barnesActionSlope B Y u := by
  let F (x : ℝ) := barnesActionSlope B Y x-2*Y*x
  have d (x : ℝ) : HasDerivAt F (barnesActionSecond B Y x-2*Y) x := by
    change HasDerivAt (barnesActionSlope B Y - fun y : ℝ => 2*Y*id y)
      (barnesActionSecond B Y x-2*Y) x
    simpa only [mul_one] using (barnesActionSlope_deriv B Y x).sub ((hasDerivAt_id x).const_mul (2*Y))
  have M : Monotone F :=
    monotone_of_deriv_nonneg (fun x => (d x).differentiableAt) (fun x => by
      rw [(d x).deriv,sub_nonneg]
      exact barnesActionSecond_lower B hY x)
  have h := M hu
  have Z : F 0 = 0 := by simp [F,barnesActionSlope]
  rw [Z] at h
  exact sub_nonneg.mp h

private theorem barnesActionSlope_pos (B : ℝ) {Y : ℝ} (hY : 0 < Y) {u : ℝ} (hu : 1 ≤ u) :
    0 < barnesActionSlope B Y u :=
  (mul_pos (by positivity) (zero_lt_one.trans_le hu : 0 < u)).trans_le
    (barnesActionSlope_lower B hY (zero_le_one.trans hu))

private theorem barnesActionSlope_limit (B : ℝ) {Y : ℝ} (hY : 0 < Y) :
    Tendsto (barnesActionSlope B Y) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop (show 0 < 2*Y by positivity))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  exact barnesActionSlope_lower B hY hu

private theorem barnesAction_neg (B Y u : ℝ) :
    barnesAction B Y (-u) = barnesAction (-B) Y u := by
  simp only [barnesAction,barnesCurvature,neg_sq,Real.cosh_neg,Real.sinh_neg]
  ring

noncomputable def barnesTail (B Y : ℝ) (w : ℂ) : ℂ :=
  laplaceTailBoundary (barnesAction B Y) (barnesActionSlope B Y) (barnesActionSecond B Y) w

private theorem barnesTail_eq_integral (B : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 < w.re) :
    barnesTail B Y w = (∫ u in Ioi (1:ℝ), Complex.exp (-w*(barnesAction B Y u:ℂ))) := by
  have wn : w ≠ 0 := fun h => hw.ne' (by rw [h,zero_re])
  exact (laplaceTailBoundary_eq_integral hw.le wn (fun u _ => barnesAction_deriv B Y u)
    (fun u _ => barnesActionSlope_deriv B Y u)
    (fun u _ => (by positivity : 0 ≤ Y*u^2).trans (barnesAction_lower B hY u))
    (fun _ h => barnesActionSlope_pos B hY h)
    (fun u _ => (show 0 ≤ 2*Y by positivity).trans (barnesActionSecond_lower B hY u))
    (barnesActionSlope_limit B hY) (norm_barnesSaddleIntegral_le B hY hw).1.integrableOn).symm

private theorem barnesTail_weight_integral (B : ℝ) {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (laplaceTailWeight (barnesActionSlope B Y) (barnesActionSecond B Y)) (Ioi 1) ∧
    (∫ u in Ioi (1:ℝ), laplaceTailWeight (barnesActionSlope B Y) (barnesActionSecond B Y) u) =
      (barnesActionSlope B Y 1)⁻¹ :=
  laplaceTailWeight_integral (fun u _ => barnesActionSlope_deriv B Y u)
    (fun _ h => barnesActionSlope_pos B hY h)
    (fun u _ => (show 0 ≤ 2*Y by positivity).trans (barnesActionSecond_lower B hY u))
    (barnesActionSlope_limit B hY)

noncomputable def barnesSaddleBoundary (B Y : ℝ) (w : ℂ) : ℂ :=
  (∫ u in Ioc (-1:ℝ) 1, Complex.exp (-w*(barnesAction B Y u:ℂ)))+
    barnesTail B Y w+barnesTail (-B) Y w

theorem barnesSaddleBoundary_eq (B : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 < w.re) :
    barnesSaddleBoundary B Y w = barnesSaddleIntegral B Y w := by
  let f (u : ℝ) := Complex.exp (-w*(barnesAction B Y u:ℂ))
  have I : Integrable f := (norm_barnesSaddleIntegral_le B hY hw).1
  have L : ∫ u in Iic (-1:ℝ), f u = barnesTail (-B) Y w := by
    rw [barnesTail_eq_integral (-B) hY hw,← integral_comp_neg_Ioi]
    simp only [f,barnesAction_neg]
  have Ib : IntegrableOn f (Iic (1:ℝ)) := I.integrableOn
  have Ia : IntegrableOn f (Iic (-1:ℝ)) := I.integrableOn
  have J := intervalIntegral.integral_Iic_sub_Iic Ia Ib
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),L] at J
  unfold barnesSaddleBoundary barnesSaddleIntegral
  change (∫ u in Ioc (-1:ℝ) 1, f u)+barnesTail B Y w+barnesTail (-B) Y w = ∫ u, f u
  rw [barnesTail_eq_integral B hY hw,← intervalIntegral.integral_Iic_add_Ioi I.integrableOn I.integrableOn]
  change _+ (∫ u in Ioi (1:ℝ), f u)+_ = (∫ u in Iic (1:ℝ), f u)+_
  linear_combination -J

theorem barnesSaddleBoundary_continuousOn (B : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ContinuousOn (barnesSaddleBoundary B Y) ({w : ℂ | 0 ≤ w.re} \ {0}) := by
  let U : Set ℂ := {w : ℂ | 0 ≤ w.re} \ {0}
  let E (w : ℂ) (u : ℝ) := Complex.exp (-w*(barnesAction B Y u:ℂ))
  have ct (V : ℝ) : ContinuousOn (barnesTail V Y) U := by
    apply laplaceTailBoundary_continuousOn
    · unfold barnesAction
      exact Continuous.continuousOn (by fun_prop)
    · intro u _
      exact (by positivity : 0 ≤ Y*u^2).trans (barnesAction_lower V hY u)
    · exact fun u _ => (show 0 ≤ 2*Y by positivity).trans (barnesActionSecond_lower V hY u)
    · exact (barnesActionSlope_pos V hY le_rfl).ne'
    · exact (barnesTail_weight_integral V hY).1
  have c₀ : ContinuousOn (fun w => ∫ u in Ioc (-1:ℝ) 1, E w u) U := by
    intro w hw
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1:ℝ))
    · exact Eventually.of_forall (fun z => (show Continuous (E z) by unfold E barnesAction; fun_prop).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      apply Eventually.of_forall
      intro u
      have zp : 0 ≤ z.re := hz.1
      unfold E
      rw [norm_exp,Real.exp_le_one_iff,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zp)
        ((by positivity : 0 ≤ Y*u^2).trans (barnesAction_lower B hY u))
    · exact integrableOn_const ((Real.volume_Ioc ..).trans_ne ENNReal.ofReal_ne_top)
    · exact Eventually.of_forall (fun u =>
        (show Continuous (fun z : ℂ => E z u) by unfold E; fun_prop).continuousAt.continuousWithinAt)
  intro w hw
  exact ((c₀ w hw).add (ct B w hw)).add (ct (-B) w hw)

theorem norm_barnesSaddleBoundary_le (B : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 ≤ w.re)
    (wn : w ≠ 0) : ‖barnesSaddleBoundary B Y w‖ ≤ 2+2/(‖w‖*Y) := by
  have p := norm_pos_iff.mpr wn
  have t (V : ℝ) : ‖barnesTail V Y w‖ ≤ 1/(‖w‖*Y) := by
    obtain ⟨I,E⟩ := barnesTail_weight_integral V hY
    apply (norm_laplaceTailBoundary_le hw wn
      (fun u _ => (by positivity : 0 ≤ Y*u^2).trans (barnesAction_lower V hY u))
      (barnesActionSlope_pos V hY le_rfl)
      (fun u _ => (show 0 ≤ 2*Y by positivity).trans (barnesActionSecond_lower V hY u))
      I E).trans
    have v := barnesActionSlope_lower V hY (u := 1) zero_le_one
    rw [mul_one] at v
    calc
      _ ≤ 2/(‖w‖*(2*Y)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left v p.le)
      _ = _ := by field_simp [p.ne',hY.ne'] <;> ring
  let f (u : ℝ) := Complex.exp (-w*(barnesAction B Y u:ℂ))
  have C : ‖∫ u in Ioc (-1:ℝ) 1, f u‖ ≤ 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (fun u _ => ?_)).trans ?_
    · unfold f
      rw [norm_exp,Real.exp_le_one_iff,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw)
        ((by positivity : 0 ≤ Y*u^2).trans (barnesAction_lower B hY u))
    · norm_num
  unfold barnesSaddleBoundary
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add C (t B))) (t (-B))) |>.trans_eq ?_
  ring

theorem barnesSaddleIntegral_differentiableAt (B : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (barnesSaddleIntegral B Y) w := by
  let d := w.re/4
  have dp : 0 < d := by unfold d; positivity
  have W {z : ℂ} (hz : z ∈ ball w (2*d)) : d ≤ z.re := by
    have h := (abs_re_le_norm (z-w)).trans_lt (by simpa only [Metric.mem_ball,dist_eq_norm] using hz)
    rw [sub_re] at h
    have H := (abs_lt.mp h).1
    unfold d at *
    linarith only [H,hw]
  unfold barnesSaddleIntegral
  apply differentiableAt_integral_of_dominated_holomorphic dp (B := fun u => Real.exp (-(Y*d)*u^2))
  · exact fun z _ => (show Continuous (fun u : ℝ => Complex.exp (-z*(barnesAction B Y u:ℂ))) by
      unfold barnesAction
      fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall (fun u => (show Differentiable ℂ
      (fun z : ℂ => Complex.exp (-z*(barnesAction B Y u:ℂ))) by fun_prop).differentiableOn)
  · apply Eventually.of_forall
    intro u z hz
    rw [norm_exp,Real.exp_le_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    have L := mul_le_mul_of_nonneg_right (W hz) (show 0 ≤ Y*u^2 by positivity)
    have H := mul_le_mul_of_nonneg_left (barnesAction_lower B hY u) (dp.le.trans (W hz))
    nlinarith only [L,H]
  · exact integrable_exp_neg_mul_sq (mul_pos hY dp)

end GLZ.WaveNodes
