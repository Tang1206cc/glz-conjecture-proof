module

public import GLZ.ExteriorRealIntegral
public import GLZ.BarnesSaddleBoundary
public import GLZ.SectorRotation

/-! Both exterior branches can rotate to the fast ray while the common
Barnes action stays in its original real coordinate. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set MeasureTheory Filter GLZ.WaveNodes GLZ.PositivePhase
open scoped Topology

noncomputable def realExteriorRayAmplitude (A B b : ℝ) (w : ℂ) : ℂ :=
  reflectionAmplitude A B b w*barnesSaddleBoundary ((A+B)*b) 1 w

private theorem realExteriorRayAmplitude_diff {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ (realExteriorRayAmplitude A B b) w := by
  have wn : w ≠ 0 := fun e => hw.ne' (by rw [e,zero_re])
  have R := reflectionAmplitude_differentiableAt hA hB hb hw.le wn
  have H : DifferentiableAt ℂ (barnesSaddleBoundary ((A+B)*b) 1) w := by
    apply (barnesSaddleIntegral_differentiableAt ((A+B)*b) one_pos hw).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hw] with z hz
    exact barnesSaddleBoundary_eq _ one_pos hz
  exact R.mul H

private theorem realExteriorRayAmplitude_continuousOn {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) :
    ContinuousOn (realExteriorRayAmplitude A B b) ({z : ℂ | 0 ≤ z.re} \ {0}) := by
  have c := barnesSaddleBoundary_continuousOn ((A+B)*b) one_pos
  intro w hw
  obtain ⟨p,n⟩ : 0 ≤ w.re ∧ w ≠ 0 := ⟨hw.1,fun h => hw.2 (mem_singleton_iff.mpr h)⟩
  exact (reflectionAmplitude_differentiableAt hA hB hb p n).continuousAt.continuousWithinAt.mul (c w hw)

private theorem norm_realExteriorRayAmplitude_le {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {w : ℂ} (hw : 0 ≤ w.re) (wn : w ≠ 0) :
    ‖realExteriorRayAmplitude A B b w‖ ≤
      (4*Real.exp (|Real.log A-Real.log B|/2))*(1+‖w‖⁻¹^2) := by
  let M := Real.exp (|Real.log A-Real.log B|/2)
  have p := norm_reflectionAmplitude_le hA hB hb hw wn
  have q := norm_barnesSaddleBoundary_le ((A+B)*b) one_pos hw wn
  rw [mul_one] at q
  have r : 2+2/‖w‖ ≤ 4*(1+‖w‖⁻¹^2) := by
    rw [div_eq_mul_inv]
    nlinarith only [sq_nonneg (‖w‖⁻¹-1/2),sq_nonneg (‖w‖⁻¹)]
  unfold realExteriorRayAmplitude
  rw [norm_mul]
  exact (mul_le_mul p (q.trans r) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    (by change M*(4*(1+‖w‖⁻¹^2)) = (4*M)*(1+‖w‖⁻¹^2); ring)

theorem realExteriorRay_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hz : 0 < z.re) (hwz : 0 < (realExteriorRate A B b*z).re) :
    IntegrableOn (rotatedIntegrand (realExteriorRayAmplitude A B b) N (realExteriorRate A B b) z) (Ioi 0) := by
  have zn : z ≠ 0 := fun e => hz.ne' (by rw [e,zero_re])
  have P {t : ℝ} (ht : 0 < t) : 0 < (z*(t:ℂ)).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos hz ht
  apply rotatedIntegrand_integrable_on_ray zn _ (by positivity : 0 ≤ 4*Real.exp (|Real.log A-Real.log B|/2))
    (fun t ht => norm_realExteriorRayAmplitude_le hA hB hb (P ht).le
      (mul_ne_zero zn (ofReal_ne_zero.mpr ht.ne'))) hN hwz
  intro t (ht : 0 < t)
  have D := (realExteriorRayAmplitude_diff hA hB hb (P ht)).continuousAt
  exact (ContinuousAt.comp (f := fun u : ℝ => z*(u:ℂ)) D (by fun_prop)).continuousWithinAt

theorem realExteriorMoment_eq_rotatedRay {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (hW : 0 < (realExteriorRate A B b).re)
    {z : ℂ} (hz : 0 < z.re) (hWz : 0 < (realExteriorRate A B b*z).re) :
    realExteriorMoment A B b N =
      rotatedLaplace (realExteriorRayAmplitude A B b) N (realExteriorRate A B b) z := by
  let W := realExteriorRate A B b
  let f := realExteriorRayAmplitude A B b
  let U : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < (W*z).re}
  have cont : Continuous (fun z : ℂ => (W*z).re) := continuous_re.comp (continuous_const.mul continuous_id)
  have oU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const cont)
  have cU : Convex ℝ U := by
    apply (convex_halfSpace_re_gt 0).inter
    exact convex_halfSpace_gt (f := fun z : ℂ => (W*z).re)
      ⟨fun x y => by rw [mul_add,add_re],fun r x => by
        rw [mul_re,smul_re,smul_im,mul_re,smul_eq_mul,smul_eq_mul,smul_eq_mul]
        ring⟩ 0
  have sU {w : ℂ} (hw : w ∈ U) {t : ℝ} (ht : 0 < t) : w*(t:ℂ) ∈ U := by
    have eq (x : ℂ) : (x*(t:ℂ)).re = x.re*t := by
      simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    refine ⟨?_,?_⟩
    · change 0 < (w*(t:ℂ)).re
      rw [eq]
      exact mul_pos hw.1 ht
    · change 0 < (W*(w*(t:ℂ))).re
      rw [← mul_assoc,eq]
      exact mul_pos hw.2 ht
  have s : closure U \ {0} ⊆ {w : ℂ | 0 ≤ w.re} \ {0} := by
    have t : closure U ⊆ {w : ℂ | 0 ≤ w.re} := by
      apply closure_minimal _ (isClosed_le continuous_const continuous_re)
      intro w hw
      change 0 ≤ w.re
      exact (show 0 < w.re from hw.1).le
    exact fun w hw => ⟨t hw.1,hw.2⟩
  have DF : DifferentiableOn ℂ f U := fun w hw =>
    (realExteriorRayAmplitude_diff hA hB hb hw.1).differentiableWithinAt
  have CF : ContinuousOn f (closure U \ {0}) := (realExteriorRayAmplitude_continuousOn hA hB hb).mono s
  have BF (w : ℂ) (hw : w ∈ closure U \ {0}) :
      ‖f w‖ ≤ (4*Real.exp (|Real.log A-Real.log B|/2))*(1+‖w‖⁻¹^2) :=
    norm_realExteriorRayAmplitude_le hA hB hb (s hw).1 (by simpa only [mem_singleton_iff] using (s hw).2)
  have W₁ : 0 < (W*1).re := by rw [mul_one]; exact hW
  have z₁ : (1:ℂ) ∈ U := ⟨by simp,W₁⟩
  have E := rotatedLaplace_eq_on_sector oU cU (by intro w hw t ht; exact @sU w hw t ht)
    DF CF (by positivity) BF hN (fun w h => h.2) (show z ∈ U from ⟨hz,hWz⟩) (subset_closure z₁) W₁
  rw [← E,realExteriorMoment_eq_radial hA hB hb hN hW,rotatedLaplace,one_pow,one_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  unfold rotatedIntegrand f realExteriorRayAmplitude
  rw [one_mul,mul_one,barnesSaddleBoundary_eq _ one_pos (by simpa only [ofReal_re] using ht)]
  unfold W
  ring

end GLZ.ExteriorGamma
