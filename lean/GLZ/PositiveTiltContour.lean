module

public import GLZ.PositiveLaplaceScales
public import GLZ.GammaLinearDamping
public import GLZ.GraphContour

/-! After the first rotation the left half-line can move down by pi/2.
The bridge at the origin keeps the orientation of the original integral. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex MeasureTheory Set Filter GLZ.Contours
open scoped Topology

private theorem scale_tilt_re : 0 < (1+I:ℂ).re := by simp
private theorem scale_tilt_ne : (1+I:ℂ) ≠ 0 := by
  intro h
  exact scale_tilt_re.ne' (by rw [h,zero_re])
private theorem scale_tilt_decay_nonneg : 0 ≤ ((-I)*(1+I)).re := by rw [scale_tilt_exponent]; simp

private theorem tilt_line_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) {t W : ℝ} (ht : 0 < t) (hW : 0 < W)
    {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S)
    (rate : ∀ v ∈ S, W+|v|/2 ≤ ((1-I)*complexReflectionPhase A B b (P v)).re) :
    IntegrableOn (fun v => scaledReflectionDensity A B b N (1+I) t (P v)) S := by
  let M := 2*Real.exp (|Real.log A-Real.log B|/2)
  let k := min (W/2) (1/2:ℝ)
  let C := M*(2/k^2)*(t^(N-2)*Real.exp (-(W/2)*t))
  have i : IntegrableOn (fun v : ℝ => (1+v^2)⁻¹) S := integrable_inv_one_add_sq.integrableOn
  have cF := ((scaledReflectionDensity_differentiable A B b N (1+I) t).continuous.comp cP)
  apply (i.const_mul C).mono' cF.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hS (μ := volume)] with v hv
  have R := rate v hv
  rw [show W+|v|/2 = W+(1/2:ℝ)*|v| by ring,← scale_tilt_exponent] at R
  have H := norm_scaledReflectionDensity_le hA hB hb N scale_tilt_re.le scale_tilt_ne
    scale_tilt_decay_nonneg ht R
  have hm : 0 ≤ M := by unfold M; positivity
  refine H.trans ((mul_le_mul_of_nonneg_left (gamma_linear_damping_le hN hW
    (by norm_num : (0:ℝ) < 1/2) ht v) hm).trans_eq ?_)
  change M*((2/k^2)*((1+v^2)⁻¹*(t^(N-2)*Real.exp (-(W/2)*t)))) = C*(1+v^2)⁻¹
  unfold C
  ring

theorem exterior_tilt_real_lower {A B b : ℝ} (hp : 0 ≤ reflectionNu A B b)
    (hn : reflectionNu A B b < 1/4) (v : ℝ) :
    reflectionClock A B b+|v|/2 ≤ ((1-I)*complexReflectionPhase A B b (v:ℂ)).re := by
  rcases le_total v 0 with h | h
  · have H := exterior_tilt_left_lower hn h
      (show Real.pi/2 ∈ Icc (0:ℝ) (Real.pi/2) from ⟨Real.pi_div_two_pos.le,le_rfl⟩)
    simpa only [shiftedPoint_real] using H
  · exact exterior_tilt_right_lower hp hn h

theorem tilted_reflection_broken {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t)
    (hn : reflectionNu A B b < 1/4) :
    let F := scaledReflectionDensity A B b N (1+I) t
    (∫ v : ℝ, F (v:ℂ)) =
      (∫ v in Iic (0:ℝ), F (shiftedPoint v 0))+
      (∫ δ in Icc (0:ℝ) (Real.pi/2), F (shiftedPoint 0 δ))*I+
      ∫ v in Ioi (0:ℝ), F (v:ℂ) := by
  let F := scaledReflectionDensity A B b N (1+I) t
  let W := reflectionClock A B b
  let h := -(Real.pi/2)
  have hA := hB.trans hAB
  have hp : 0 < reflectionNu A B b := by unfold reflectionNu; positivity
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by linarith)
  have iR : Integrable (fun v : ℝ => F (v:ℂ)) :=
    integrableOn_univ.mp (tilt_line_integrable hA hB hb hN ht hW
      Complex.continuous_ofReal MeasurableSet.univ (fun v _ => exterior_tilt_real_lower hp.le hn v))
  have iL : IntegrableOn (fun v : ℝ => F ((v:ℂ)+(h:ℂ)*I)) (Iic 0) := by
    apply tilt_line_integrable hA hB hb hN ht hW
      (Complex.continuous_ofReal.add continuous_const) measurableSet_Iic
    intro v (hv : v ≤ 0)
    change W+|v|/2 ≤ ((1-I)*complexReflectionPhase A B b ((v:ℂ)+(h:ℂ)*I)).re
    dsimp only [h]
    rw [← shiftedPoint_left v]
    exact exterior_tilt_left_lower hn hv ⟨le_rfl,Real.pi_div_two_pos.le⟩
  have side (v y : ℝ) (hv : v ≤ 0) (hy : y ∈ Icc h 0) :
      ‖F ((v:ℂ)+(y:ℂ)*I)‖ ≤ 2*Real.exp (|Real.log A-Real.log B|/2)*
        (t^N*Real.exp (-(W+|v|/2)*t)) := by
    let δ := y+Real.pi/2
    have hd : δ ∈ Icc (0:ℝ) (Real.pi/2) := by
      have y₁ := hy.1
      have y₂ := hy.2
      change -(Real.pi/2) ≤ y at y₁
      exact ⟨by dsimp [δ]; linarith,by dsimp [δ]; linarith⟩
    have e : shiftedPoint v δ = (v:ℂ)+(y:ℂ)*I := by unfold shiftedPoint δ; push_cast; ring
    have H := exterior_tilt_left_lower hn hv hd
    rw [e,← scale_tilt_exponent] at H
    exact norm_scaledReflectionDensity_le hA hB hb N scale_tilt_re.le scale_tilt_ne
      scale_tilt_decay_nonneg ht H
  have end_zero : Tendsto (fun v => verticalJoin F v h) atBot (𝓝 0) := by
    let M := 2*Real.exp (|Real.log A-Real.log B|/2)*t^N*Real.exp (-W*t)*(-h)
    have T : Tendsto (fun v : ℝ => M*Real.exp (-(t/2)*|v|)) atBot (𝓝 0) := by
      have D := (tendsto_const_mul_atBot_of_neg (show -(t/2) < 0 by linarith)).mpr
        (tendsto_abs_atBot_atTop : Tendsto abs atBot atTop)
      simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp D).const_mul M
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ T
    filter_upwards [eventually_le_atBot (0:ℝ)] with v hv
    have e : -(W+|v|/2)*t = -W*t+(-(t/2)*|v|) := by ring
    have H := norm_verticalJoin_le (F := F) (v := v) (h := h)
      (neg_nonpos.mpr Real.pi_div_two_pos.le) (fun y hy => side v y hv hy)
    rw [e,Real.exp_add] at H
    exact H.trans_eq (by unfold M; ring)
  have cut := integral_Iic_shift (scaledReflectionDensity_differentiable A B b N (1+I) t)
    h iR.integrableOn iL end_zero
  have H : (∫ v : ℝ, F (v:ℂ)) = (∫ v in Iic (0:ℝ), F (v:ℂ))+
      ∫ v in Ioi (0:ℝ), F (v:ℂ) := by
    have D := setIntegral_union (Iic_disjoint_Ioi (le_rfl : (0:ℝ) ≤ 0))
      measurableSet_Ioi iR.integrableOn iR.integrableOn
    simpa only [Iic_union_Ioi,Measure.restrict_univ] using D
  have left : (∫ v in Iic (0:ℝ), F ((v:ℂ)+(h:ℂ)*I)) =
      ∫ v in Iic (0:ℝ), F (shiftedPoint v 0) := by simp_rw [shiftedPoint_left,h]
  have bridge : verticalJoin F 0 h =
      (∫ δ in Icc (0:ℝ) (Real.pi/2), F (shiftedPoint 0 δ))*I := by
    have e (y : ℝ) : shiftedPoint 0 (y+Real.pi/2) = ((0:ℝ):ℂ)+(y:ℂ)*I := by
      unfold shiftedPoint
      push_cast
      ring
    have C := intervalIntegral.integral_comp_add_right (f := fun y => F (shiftedPoint 0 y))
      (a := h) (b := 0) (Real.pi/2)
    simp_rw [e,show h+Real.pi/2 = 0 by unfold h; ring,zero_add] at C
    rw [verticalJoin,C,intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← integral_Icc_eq_integral_Ioc]
  dsimp only
  rw [H,cut,left,bridge]

end GLZ.PositivePhase
