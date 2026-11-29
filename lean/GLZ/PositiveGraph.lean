module

public import GLZ.PositiveContourSpeed
public import GLZ.GraphContour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp

/-! For each positive radial variable the reflected exponential splits
into the same two terms on the real line and on the saddle graph. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.Contours
open scoped Topology

noncomputable def reflectedExp (A B b q : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(q:ℂ)*complexReflectionPhase A B b z)-
    Complex.exp (-(q:ℂ)*(complexReflectionPhase A B b z+(reflectionShift A b:ℂ)))

theorem reflectedExp_differentiable (A B b q : ℝ) : Differentiable ℂ (reflectedExp A B b q) := by
  unfold reflectedExp complexReflectionPhase
  fun_prop

theorem norm_reflectedExp_le {A B b q : ℝ} {z : ℂ} {R : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ reflectionShift A b) (hR : R ≤ (complexReflectionPhase A B b z).re) :
    ‖reflectedExp A B b q z‖ ≤ 2*Real.exp (-q*R) := by
  unfold reflectedExp
  apply (norm_sub_le _ _).trans
  simp only [norm_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re]
  have X := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hR hq))
  have Y := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (hR.trans (le_add_of_nonneg_right hδ)) hq))
  linarith only [X,Y]

theorem abs_le_two_cosh (v : ℝ) : |v| ≤ 2*Real.cosh v := by
  rw [← Real.cosh_abs v,Real.cosh_eq]
  linarith [Real.add_one_le_exp |v|,Real.exp_pos (-|v|)]

theorem integrable_exp_neg_abs_mul {r : ℝ} (hr : 0 < r) :
    Integrable fun v : ℝ => Real.exp (-r*|v|) := by
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic hr 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Iic (s := Iic (0:ℝ)) (μ := volume)] with v hv
    rw [abs_of_nonpos hv,mul_neg,neg_mul,neg_neg]
  · apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with v hv
    change Real.exp (-r*v) = Real.exp (-r*|v|)
    rw [abs_of_nonneg hv.le]

private theorem cosh_damping_le {r : ℝ} (hr : 0 ≤ r) (v : ℝ) :
    Real.exp (-r*Real.cosh v) ≤ Real.exp (-(r/2)*|v|) := by
  have D := mul_le_mul_of_nonneg_left (abs_le_two_cosh v) hr
  exact Real.exp_le_exp.mpr (by nlinarith only [D])

theorem integrable_exp_neg_cosh_mul {r : ℝ} (hr : 0 < r) :
    Integrable fun v : ℝ => Real.exp (-r*Real.cosh v) := by
  apply (integrable_exp_neg_abs_mul (half_pos hr)).mono' (by fun_prop)
  exact ae_of_all _ (fun v => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact cosh_damping_le hr.le v)

/-- The exponential damping on the exterior vertical segments closes
the graph deformation for each positive radial variable. -/
theorem reflectedExp_graph_exterior {A B b q : ℝ}
    (hp : 0 < reflectionNu A B b) (hn : reflectionNu A B b < 1/4)
    (hδ : 0 ≤ reflectionShift A b) (hq : 0 < q) :
    (∫ v : ℝ, reflectedExp A B b q (v:ℂ)) =
      ∫ v : ℝ, reflectedExp A B b q (contourPoint (reflectionNu A B b) v)*
        contourTangent (reflectionNu A B b) v := by
  let ν := reflectionNu A B b
  let F := reflectedExp A B b q
  let height (v : ℝ) := contourAngle ν v-Real.pi/2
  let E (v : ℝ) := Real.exp (-(q/2)*Real.cosh v)
  have hν : ν ∈ Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
  have d (x : ℝ) : HasDerivAt height (contourSpeed ν x) x :=
    (contourAngle_derivative hν x).sub_const _
  have eq (x : ℝ) : graphPoint height x = contourPoint ν x := by
    unfold graphPoint height contourPoint
    push_cast
    ring
  have HB (v : ℝ) : height v ≤ 0 ∧ -height v ≤ Real.pi/2 := by
    obtain ⟨s,t⟩ := contourAngle_bounds (v := v) hp hν.2
    have hb : 0 ≤ Real.arccos ν := Real.arccos_nonneg _
    dsimp [height]
    exact ⟨sub_nonpos.mpr t.le,by linarith⟩
  have L (v y : ℝ) (hy : y ∈ Icc (height v) 0) : ‖F ((v:ℂ)+(y:ℂ)*I)‖ ≤ 2*E v := by
    let δ := y+Real.pi/2
    have hb : Real.arccos ν ≤ contourAngle ν v := (contourAngle_bounds hp hν.2).1
    have hd : δ ∈ Icc (Real.arccos ν) (Real.pi/2) := by
      have S := hy.1
      have T := hy.2
      change contourAngle ν v-Real.pi/2 ≤ y at S
      exact ⟨by dsimp [δ]; linarith,by dsimp [δ]; linarith⟩
    have H := reflectionPhase_real_ge_exterior hp hn (v := v) hd
    have Z : (v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I = (v:ℂ)+(y:ℂ)*I := by
      unfold δ
      push_cast
      ring
    rw [Z] at H
    have P := norm_reflectedExp_le hq.le hδ H
    rw [show -q*(1/2*Real.cosh v) = -(q/2)*Real.cosh v by ring] at P
    exact P
  have HF := reflectedExp_differentiable A B b q
  have intE : Integrable E := integrable_exp_neg_cosh_mul (half_pos hq)
  have intR : Integrable (fun v : ℝ => F (v:ℂ)) := by
    apply (intE.const_mul 2).mono' (HF.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    refine ae_of_all _ (fun v => ?_)
    change ‖F (v:ℂ)‖ ≤ 2*E v
    simpa only [ofReal_zero,zero_mul,add_zero] using L v 0 ⟨(HB v).1,le_rfl⟩
  let K : ℝ := 1+ν/Real.sqrt (1-ν^2)
  have intG : Integrable (fun x : ℝ => F (graphPoint height x)*(1+(contourSpeed ν x:ℂ)*I)) := by
    have ct : Continuous (graphPoint height) := by
      have h : Continuous height := (show Differentiable ℝ height from
        fun x => (d x).differentiableAt).continuous
      unfold graphPoint
      exact Complex.continuous_ofReal.add
        ((Complex.continuous_ofReal.comp h).mul continuous_const)
    have m : Measurable (contourTangent ν) :=
      measurable_const.add ((Complex.continuous_ofReal.measurable.comp
        (contourSpeed_measurable hν)).mul_const _)
    apply (intE.const_mul (2*K)).mono'
      (((HF.continuous.comp ct).measurable.mul m).aestronglyMeasurable)
    filter_upwards with v
    change ‖F (graphPoint height v)*contourTangent ν v‖ ≤ (2*K)*E v
    rw [norm_mul]
    have H : ‖F (graphPoint height v)‖ ≤ 2*E v := L v _ ⟨le_rfl,(HB v).1⟩
    have T : ‖contourTangent ν v‖ ≤ K := norm_contourTangent_le hν v
    nlinarith only [mul_le_mul H T (norm_nonneg _) (show 0 ≤ 2*E v by dsimp [E]; positivity)]
  have vanish {l : Filter ℝ} (h : Tendsto abs l atTop) :
      Tendsto (fun v => verticalJoin F v (height v)) l (𝓝 0) := by
    have lim : Tendsto (fun v : ℝ => Real.pi*Real.exp (-(q/4)*|v|)) l (𝓝 0) := by
      have H := ((tendsto_const_mul_atBot_of_neg (show -(q/4) < 0 by linarith)).mpr h)
      simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_atBot.comp H).const_mul Real.pi
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ lim
    intro v
    calc
      _ ≤ (2*E v)*(-height v) := norm_verticalJoin_le (HB v).1 (fun y hy => L v y hy)
      _ ≤ Real.pi*E v := by
        nlinarith only [mul_le_mul_of_nonneg_left (HB v).2 (show 0 ≤ 2*E v by dsimp [E]; positivity)]
      _ ≤ _ := by
        have hD := cosh_damping_le (half_pos hq).le v
        have e : -(q/2/2) = -(q/4) := by ring
        rw [e] at hD
        exact mul_le_mul_of_nonneg_left hD Real.pi_pos.le
  have H := integral_graph_eq_real HF d intR intG
    (vanish tendsto_abs_atTop_atTop) (vanish tendsto_abs_atBot_atTop)
  simpa only [eq,F,contourTangent] using H

end GLZ.PositivePhase
