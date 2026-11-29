module

public import GLZ.SaddleUnitRateFubini

/-! The two Laplace transforms admit either a common rotation or separate
unit-rate rotations. Both representations retain the same saddle moment. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.ExteriorGamma GLZ.GammaExpectation

noncomputable def saddleCoupledFactor (W β Δ q t : ℝ) : ℂ :=
  1-Complex.exp (-((Δ:ℂ)/saddleUnitRatePhase W β 0 t)*(q:ℂ))

theorem saddleUnitRatePhase_unshifted (W β t : ℝ) :
    saddleUnitRatePhase W β 0 t = saddleValue W β*((1+t:ℝ):ℂ) := by
  simp only [saddleUnitRatePhase,ofReal_zero,add_zero]

theorem saddleUnitRatePhase_re_nonneg {W β Δ t : ℝ}
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) :
    0 ≤ (saddleUnitRatePhase W β Δ t).re := by
  rw [saddleUnitRatePhase,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,saddleValue_re]
  exact add_nonneg (mul_nonneg (realPart_pos hβ).le (by positivity)) hΔ

theorem norm_saddleCoupledFactor_le_two {W β Δ q t : ℝ}
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hΔ : 0 ≤ Δ) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ‖saddleCoupledFactor W β Δ q t‖ ≤ 2 := by
  let C := saddleUnitRatePhase W β 0 t
  have cr := saddleUnitRatePhase_re_nonneg (W := W) hβ le_rfl ht
  change ‖1-Complex.exp (-((Δ:ℂ)/C)*(q:ℂ))‖ ≤ 2
  have r : (-((Δ:ℂ)/C)*(q:ℂ)).re ≤ 0 := by
    rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,div_eq_mul_inv,mul_re,
      ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hΔ (div_nonneg cr (normSq_nonneg C))) hq)
  refine (norm_sub_le _ _).trans ?_
  have e := Real.exp_le_one_iff.mpr r
  rw [norm_one,norm_exp]
  linarith only [e]

theorem saddleCoupledDensity_integrable {A B b Δ W β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hΔ : 0 ≤ Δ) (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun p : ℝ×ℝ => saddleUnitRateDensity A B b 0 N hW hβ p.1 p.2*
      saddleCoupledFactor W β Δ p.1 p.2) (positiveVolume.prod positiveVolume) := by
  let F := Function.uncurry (saddleUnitRateDensity A B b 0 N hW hβ)
  let H (p : ℝ×ℝ) := saddleCoupledFactor W β Δ p.1 p.2
  let μ := positiveVolume.prod positiveVolume
  have iF : Integrable F μ := saddleUnitRateDensity_integrable hA hB hb le_rfl hW hβ hN
  have mH : Measurable H := by
    unfold H saddleCoupledFactor saddleUnitRatePhase
    have c : Continuous (fun p : ℝ×ℝ => saddleValue W β*((1+p.2:ℝ):ℂ)+(0:ℝ)) := by fun_prop
    have q : Continuous (fun p : ℝ×ℝ => (p.1:ℂ)) := continuous_ofReal.comp continuous_fst
    exact measurable_const.sub (Complex.continuous_exp.measurable.comp
      ((measurable_const.div c.measurable).neg.mul q.measurable))
  change Integrable (F*H) μ
  apply (iF.norm.const_mul (2:ℝ)).mono' (iF.aestronglyMeasurable.mul mH.aestronglyMeasurable)
  filter_upwards [ae_positive_pair] with p hp
  change ‖F p*H p‖ ≤ 2*‖F p‖
  rw [norm_mul,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (norm_saddleCoupledFactor_le_two hβ hΔ hp.1.le hp.2.le) (norm_nonneg _)

theorem schlafliMoment_eq_unit_rate_coupled {A B b β : ℝ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hν : reflectionNu A B b = Real.cos β)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := reflectionClock A B b
    let hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
    let Δ := reflectionShift A b
    schlafliMoment A B b N = ∫ q, (∫ t,
      saddleUnitRateDensity A B b 0 N hW hβ q t*saddleCoupledFactor W β Δ q t ∂positiveVolume)
        ∂positiveVolume := by
  let W := reflectionClock A B b
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
  let Δ := reflectionShift A b
  let F (q t : ℝ) := saddleUnitRateDensity A B b 0 N hW hβ q t*saddleCoupledFactor W β Δ q t
  let C := saddleValue W β
  let μ := positiveVolume
  have hA := hB.trans hAB
  have hΔ : 0 ≤ Δ := by unfold Δ reflectionShift; positivity
  have iF : Integrable (Function.uncurry F) (μ.prod μ) :=
    saddleCoupledDensity_integrable hA hB hb hΔ hW hβ hN
  change schlafliMoment A B b N = ∫ q, (∫ t, F q t ∂μ) ∂μ
  rw [schlafliMoment_eq_saddle_transform hB hAB hb hβ hν hN,integral_integral_swap iF]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
  let V := saddleUnitRatePhase W β 0 t
  let Z := saddleLaplaceScale V
  have hi : 0 < V.im := by unfold V; rw [saddleUnitRatePhase_im]; positivity
  have hr : 0 ≤ V.re := saddleUnitRatePhase_re_nonneg hβ le_rfl ht.le
  rw [← saddleUnitRatePhase_unshifted,reflectionRayDifference_unit_rate hA hB hb N hi hr hΔ]
  rw [← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with q
  unfold F saddleUnitRateDensity saddleCoupledFactor
  ring

theorem schlafliMoment_eq_unit_rate_separate {A B b β : ℝ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hν : reflectionNu A B b = Real.cos β)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := reflectionClock A B b
    let hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
    let Δ := reflectionShift A b
    schlafliMoment A B b N = ∫ q, (∫ t,
      (saddleUnitRateDensity A B b 0 N hW hβ q t-saddleUnitRateDensity A B b Δ N hW hβ q t)
        ∂positiveVolume) ∂positiveVolume := by
  let W := reflectionClock A B b
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
  let Δ := reflectionShift A b
  let F := saddleUnitRateDensity A B b 0 N hW hβ
  let G := saddleUnitRateDensity A B b Δ N hW hβ
  let μ := positiveVolume
  have hA := hB.trans hAB
  have hΔ : 0 ≤ Δ := by unfold Δ reflectionShift; positivity
  have iF : Integrable (Function.uncurry F) (μ.prod μ) :=
    saddleUnitRateDensity_integrable hA hB hb le_rfl hW hβ hN
  have iG : Integrable (Function.uncurry G) (μ.prod μ) :=
    saddleUnitRateDensity_integrable hA hB hb hΔ hW hβ hN
  change schlafliMoment A B b N = ∫ q, (∫ t, (F q t-G q t) ∂μ) ∂μ
  rw [schlafliMoment_eq_saddle_transform hB hAB hb hβ hν hN,integral_integral_swap (iF.sub iG)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi,
    iF.prod_left_ae,iG.prod_left_ae] with t (ht : 0 < t) f g
  change Integrable (fun q => F q t) μ at f
  change Integrable (fun q => G q t) μ at g
  have i (D : ℝ) : 0 < (saddleUnitRatePhase W β D t).im := by
    rw [saddleUnitRatePhase_im]
    positivity
  have id (D : ℝ) : (∫ q, saddleUnitRateDensity A B b D N hW hβ q t ∂μ) =
      saddlePairSlope hW hβ t*reflectionRayIntegral A B b N (saddleUnitRatePhase W β D t) := by
    rw [reflectionRayIntegral_unit_rate hA hB hb N (i D),← mul_assoc,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with q
    unfold saddleUnitRateDensity
    ring
  rw [integral_sub f g,show (∫ q, F q t ∂μ) = _ from id 0,
    show (∫ q, G q t ∂μ) = _ from id Δ,← mul_sub]
  simp only [saddleUnitRatePhase,ofReal_zero,add_zero,W,Δ]

end GLZ.PositivePhase
