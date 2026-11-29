module

public import GLZ.PositiveTiltContour
import Mathlib.Analysis.Real.Pi.Bounds

/-! The rotated, translated contour reproduces the exterior reflected
moment. The radial and contour integrations are absolutely convergent. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex MeasureTheory Set Filter GLZ.ExteriorGamma

noncomputable def scaledContourIntegral (A B b : ℝ) (N : ℕ) (s : ℂ)
    (P : ℝ → ℂ) (S : Set ℝ) : ℂ :=
  ∫ v in S, ∫ t, scaledReflectionDensity A B b N s t (P v) ∂positiveVolume

noncomputable def brokenContourMoment (A B b : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  scaledContourIntegral A B b N s (fun v => shiftedPoint v 0) (Iic 0)+
    scaledContourIntegral A B b N s (shiftedPoint 0) (Icc 0 (Real.pi/2))*I+
    scaledContourIntegral A B b N s Complex.ofReal (Ioi 0)

theorem scaledContour_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 0 ≤ s.re) (hs' : s ≠ 0) (hr : 0 ≤ (-I*s).re)
    {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S) {W a : ℝ} (hW : 0 < W) (ha : 0 < a)
    (rate : ∀ v ∈ S, W+a*|v| ≤ ((-I*s)*complexReflectionPhase A B b (P v)).re) :
    Integrable (fun p : ℝ×ℝ => scaledReflectionDensity A B b N s p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume) := by
  let μ := volume.restrict S
  let M := 2*Real.exp (|Real.log A-Real.log B|/2)
  have cA : ContinuousOn (fun t : ℝ => reflectionAmplitude A B b (s*(t:ℂ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have hp : 0 ≤ (s*(t:ℂ)).re := by
      rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_nonneg hs ht.le
    have nz := mul_ne_zero hs' (ofReal_ne_zero.mpr ht.ne')
    have D : ContinuousAt (fun u : ℝ => s*(u:ℂ)) t := (continuous_const.mul continuous_ofReal).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => s*(u:ℂ))
      (reflectionAmplitude_differentiableAt hA hB hb hp nz).continuousAt D).continuousWithinAt
  have mA : AEStronglyMeasurable (fun p : ℝ×ℝ => reflectionAmplitude A B b (s*(p.2:ℂ)))
      (μ.prod positiveVolume) := (cA.aestronglyMeasurable measurableSet_Ioi).comp_snd
  have f : Continuous (fun p : ℝ×ℝ => (p.2:ℂ)^N) := by fun_prop
  have c : Continuous (fun p : ℝ×ℝ =>
      Complex.exp (-((-I*s)*complexReflectionPhase A B b (P p.1))*(p.2:ℂ))-
        Complex.exp (-((-I*s)*(complexReflectionPhase A B b (P p.1)+
          (reflectionShift A b:ℂ)))*(p.2:ℂ))) := by
    unfold complexReflectionPhase
    fun_prop
  have meas : AEStronglyMeasurable (fun p : ℝ×ℝ => scaledReflectionDensity A B b N s p.2 (P p.1))
      (μ.prod positiveVolume) := (f.aestronglyMeasurable.mul mA).mul c.aestronglyMeasurable
  have vpos : ∀ᵐ p ∂(μ.prod positiveVolume), p.1 ∈ S :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst).eventually (ae_restrict_mem hS)
  have tpos : ∀ᵐ p ∂(μ.prod positiveVolume), 0 < p.2 :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually
      (ae_restrict_mem measurableSet_Ioi)
  apply integrable_of_gamma_damping hN hW ha (show 0 ≤ M by unfold M; positivity) meas
  filter_upwards [vpos,tpos] with p hv ht
  exact norm_scaledReflectionDensity_le hA hB hb N hs hs' hr ht (rate p.1 hv)

private theorem scaledContour_swap {A B b : ℝ} {N : ℕ} {s : ℂ} {P : ℝ → ℂ} {S : Set ℝ}
    (h : Integrable (fun p : ℝ×ℝ => scaledReflectionDensity A B b N s p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume)) :
    scaledContourIntegral A B b N s P S =
      ∫ t, (∫ v in S, scaledReflectionDensity A B b N s t (P v)) ∂positiveVolume :=
  integral_integral_swap h

private theorem tilted_contour_eq_broken {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (hn : reflectionNu A B b < 1/4) :
    scaledContourIntegral A B b N (1+I) Complex.ofReal univ =
      brokenContourMoment A B b N (1+I) := by
  let W := reflectionClock A B b
  let F (t : ℝ) (z : ℂ) := scaledReflectionDensity A B b N (1+I) t z
  let L := fun v : ℝ => shiftedPoint v 0
  let B₀ := shiftedPoint 0
  let R := Complex.ofReal
  let J := Icc (0:ℝ) (Real.pi/2)
  have hA := hB.trans hAB
  have hν : 0 < reflectionNu A B b := by unfold reflectionNu; positivity
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by linarith)
  have cL : Continuous L := by unfold L shiftedPoint; fun_prop
  have cB : Continuous B₀ := by unfold B₀ shiftedPoint; fun_prop
  have cR : Continuous R := continuous_ofReal
  have sr : 0 < (1+I:ℂ).re := by simp
  have sn : (1+I:ℂ) ≠ 0 := fun e => sr.ne' (by rw [e,zero_re])
  have sd : 0 ≤ ((-I)*(1+I)).re := by rw [scale_tilt_exponent]; simp
  have rateR (v : ℝ) : W+(1/2:ℝ)*|v| ≤ ((-I*(1+I))*complexReflectionPhase A B b (R v)).re := by
    have h := exterior_tilt_real_lower hν.le hn v
    rw [scale_tilt_exponent]
    linarith only [h]
  have rateL (v : ℝ) (hv : v ∈ Iic (0:ℝ)) :
      W+(1/2:ℝ)*|v| ≤ ((-I*(1+I))*complexReflectionPhase A B b (L v)).re := by
    have h := exterior_tilt_left_lower hn hv ⟨le_rfl,Real.pi_div_two_pos.le⟩
    rw [scale_tilt_exponent]
    linarith only [h]
  have rateB (v : ℝ) (hv : v ∈ J) :
      W/2+(W/4)*|v| ≤ ((-I*(1+I))*complexReflectionPhase A B b (B₀ v)).re := by
    have h := exterior_tilt_left_lower hn (v := 0) le_rfl hv
    simp only [abs_zero,zero_div,add_zero] at h
    have p : |v| ≤ 2 := by rw [abs_of_nonneg hv.1]; linarith [hv.2,Real.pi_lt_four]
    rw [scale_tilt_exponent]
    linarith only [h,mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ W/4)]
  have iU := scaledContour_integrable hA hB hb hN sr.le sn sd cR MeasurableSet.univ
    hW (by norm_num : (0:ℝ) < 1/2) (fun v _ => rateR v)
  have iR := scaledContour_integrable hA hB hb hN sr.le sn sd cR (S := Ioi (0:ℝ)) measurableSet_Ioi
    hW (by norm_num : (0:ℝ) < 1/2) (fun v _ => rateR v)
  have iL := scaledContour_integrable hA hB hb hN sr.le sn sd cL measurableSet_Iic
    hW (by norm_num : (0:ℝ) < 1/2) rateL
  have iB := scaledContour_integrable hA hB hb hN sr.le sn sd cB measurableSet_Icc
    (half_pos hW) (by positivity : 0 < W/4) rateB
  unfold brokenContourMoment
  rw [scaledContour_swap iU,scaledContour_swap iL,scaledContour_swap iB,scaledContour_swap iR]
  simp only [Measure.restrict_univ]
  let l (t : ℝ) := ∫ v in Iic (0:ℝ), F t (L v)
  let b₀ (t : ℝ) := ∫ v in J, F t (B₀ v)
  let r (t : ℝ) := ∫ v in Ioi (0:ℝ), F t (R v)
  have il : Integrable l positiveVolume := iL.integral_prod_right
  have ib : Integrable b₀ positiveVolume := iB.integral_prod_right
  have ir : Integrable r positiveVolume := iR.integral_prod_right
  change (∫ t, (∫ v : ℝ, F t (v:ℂ)) ∂positiveVolume) =
    (∫ t, l t ∂positiveVolume)+(∫ t, b₀ t ∂positiveVolume)*I+(∫ t, r t ∂positiveVolume)
  calc
    _ = ∫ t, l t+b₀ t*I+r t ∂positiveVolume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with t ht
      exact tilted_reflection_broken hB hAB hb hN ht hn
    _ = _ := by
      have L : Integrable (fun t => l t+b₀ t*I) positiveVolume := il.add (ib.mul_const I)
      rw [integral_add L ir,integral_add il (ib.mul_const I),integral_mul_const]

private theorem contourIntegral_change {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {s s₀ : ℂ} (hs : 0 ≤ s.re) (hn : 0 ≤ (-I*s).re)
    (hs₀ : 0 < s₀.re) (hn₀ : 0 ≤ (-I*s₀).re) {P : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (hR : ∀ v ∈ S, 0 < ((-I*s)*complexReflectionPhase A B b (P v)).re)
    (hR₀ : ∀ v ∈ S, 0 < ((-I*s₀)*complexReflectionPhase A B b (P v)).re) :
    s^(N+1)*scaledContourIntegral A B b N s P S =
      s₀^(N+1)*scaledContourIntegral A B b N s₀ P S := by
  unfold scaledContourIntegral
  rw [← integral_const_mul (s^(N+1)),← integral_const_mul (s₀^(N+1))]
  apply setIntegral_congr_fun hS
  intro v hv
  exact scaledReflection_change hA hB hb N hs hn hs₀ hn₀ (hR v hv) (hR₀ v hv)

theorem reflectedMoment_eq_broken_exterior {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (hn : reflectionNu A B b < 1/4) :
    reflectedMoment A B b N = (-I)^(N+1)*brokenContourMoment A B b N 1 := by
  let W := reflectionClock A B b
  let ν := reflectionNu A B b
  have hA := hB.trans hAB
  have hν : 0 < ν := by unfold ν reflectionNu; positivity
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by linarith)
  have ts : 0 < (1+I:ℂ).re := by simp
  have td : 0 ≤ ((-I)*(1+I)).re := by rw [scale_tilt_exponent]; simp
  have os : 0 < (1:ℂ).re := by simp
  have od : 0 ≤ ((-I)*(1:ℂ)).re := by simp
  have E (z : ℂ) : ((-I)*(1:ℂ)*z).re = z.im := by
    simp [mul_re]
  have origin : scaledContourIntegral A B b N I Complex.ofReal univ = reflectedMoment A B b N := by
    unfold scaledContourIntegral reflectedMoment
    rw [Measure.restrict_univ]
    simp_rw [scaledReflectionDensity_I]
  have first : I^(N+1)*reflectedMoment A B b N =
      (1+I)^(N+1)*scaledContourIntegral A B b N (1+I) Complex.ofReal univ := by
    rw [← origin]
    apply contourIntegral_change hA hB hb N (by simp) (by rw [scale_I_exponent]; simp)
      ts td MeasurableSet.univ
    · intro v _
      rw [scale_I_exponent,one_mul]
      exact zero_lt_one.trans_le ((Real.one_le_cosh v).trans (exterior_real_ge_cosh hn v))
    · intro v _
      rw [scale_tilt_exponent]
      exact hW.trans_le ((le_add_of_nonneg_right (by positivity : 0 ≤ |v|/2)).trans
        (exterior_tilt_real_lower hν.le hn v))
  have lineL := contourIntegral_change hA hB hb N ts.le td os od (P := fun v => shiftedPoint v 0)
    measurableSet_Iic
    (fun v (hv : v ≤ 0) => by
      rw [scale_tilt_exponent]
      exact hW.trans_le ((le_add_of_nonneg_right (by positivity : 0 ≤ |v|/2)).trans
        (exterior_tilt_left_lower hn hv ⟨le_rfl,Real.pi_div_two_pos.le⟩)))
    (fun v (hv : v ≤ 0) => by
      rw [E]
      exact hW.trans_le ((le_add_of_nonneg_right
        (mul_nonneg (by linarith) (abs_nonneg v))).trans (shifted_left_im_lower hv)))
  have lineB := contourIntegral_change hA hB hb N ts.le td os od (P := shiftedPoint 0)
    (S := Icc 0 (Real.pi/2)) measurableSet_Icc
    (fun v hv => by
      rw [scale_tilt_exponent]
      exact hW.trans_le (by
        simpa only [abs_zero,zero_div,add_zero] using exterior_tilt_left_lower hn (v := 0) le_rfl hv))
    (fun v _ => by rw [E,shifted_bridge_im]; exact hW)
  have lineR := contourIntegral_change hA hB hb N ts.le td os od (P := Complex.ofReal)
    measurableSet_Ioi
    (fun v _ => by
      rw [scale_tilt_exponent]
      exact hW.trans_le ((le_add_of_nonneg_right (by positivity : 0 ≤ |v|/2)).trans
        (exterior_tilt_real_lower hν.le hn v)))
    (fun v (hv : 0 < v) => by
      rw [E,shifted_right_im]
      change 0 < W+2*ν*v
      positivity)
  have second : (1+I)^(N+1)*brokenContourMoment A B b N (1+I) = brokenContourMoment A B b N 1 := by
    unfold brokenContourMoment
    rw [mul_add,mul_add,← mul_assoc,lineL,lineB,lineR]
    simp
  rw [tilted_contour_eq_broken hB hAB hb hN hn,second] at first
  rw [← first,← mul_assoc,← mul_pow,scale_I_exponent,one_pow,one_mul]

end GLZ.PositivePhase
