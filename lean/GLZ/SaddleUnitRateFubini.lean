module

public import GLZ.SaddleMoment
public import GLZ.SaddleGammaPhase
import Mathlib.MeasureTheory.Integral.Prod

/-! Interchanging the unit-rate Gamma variable with the saddle radius
is justified by a product of integrable positive envelopes. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.ExteriorGamma GLZ.GammaExpectation

noncomputable def saddleUnitRatePhase (W β Δ t : ℝ) : ℂ :=
  saddleValue W β*((1+t:ℝ):ℂ)+(Δ:ℂ)

theorem saddleUnitRatePhase_im (W β Δ t : ℝ) :
    (saddleUnitRatePhase W β Δ t).im = W*(1+t) := by
  simp only [saddleUnitRatePhase,add_im,mul_im,ofReal_re,ofReal_im,saddleValue_im,mul_zero,zero_add,add_zero]

theorem saddleUnitRatePhase_norm_ge {W β Δ t : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) :
    ‖saddleValue W β‖*(1+t) ≤ ‖saddleUnitRatePhase W β Δ t‖ := by
  let C := saddleValue W β*((1+t:ℝ):ℂ)
  have cr : 0 ≤ C.re := by
    unfold C
    rw [mul_re,saddleValue_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg (realPart_pos hβ).le (by positivity)
  have B : ‖C‖ ≤ ‖C+(Δ:ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero]
    nlinarith only [mul_nonneg cr hΔ,sq_nonneg Δ]
  unfold C at B
  simpa only [norm_mul,norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 1+t),saddleUnitRatePhase] using B

noncomputable def saddleUnitRateDensity (A B b Δ : ℝ) (N : ℕ) {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (q t : ℝ) : ℂ :=
  let z := saddleLaplaceScale (saddleUnitRatePhase W β Δ t)
  (q:ℂ)^N*Complex.exp (-(q:ℂ))*z^(N+1)*reflectionAmplitude A B b (z*(q:ℂ))*saddlePairSlope hW hβ t

theorem saddleUnitRateDensity_integrable {A B b Δ W β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hΔ : 0 ≤ Δ) (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (Function.uncurry (saddleUnitRateDensity A B b Δ N hW hβ))
      (positiveVolume.prod positiveVolume) := by
  let r := ‖saddleValue W β‖
  let m : ℝ := (N:ℝ)+1
  let V := saddleUnitRatePhase W β Δ
  let Z (t : ℝ) := saddleLaplaceScale (V t)
  let J := saddlePairSlope hW hβ
  let F := Function.uncurry (saddleUnitRateDensity A B b Δ N hW hβ)
  let S := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let μ := positiveVolume
  have rp : 0 < r := saddleValue_norm_pos W hβ
  have m₂ : 2 ≤ m := by unfold m; exact_mod_cast (show 2 ≤ N+1 by omega)
  have D (t : ℝ) (ht : 0 < t) : 0 < (V t).im := by
    unfold V
    rw [saddleUnitRatePhase_im]
    positivity
  have zn (t : ℝ) (ht : 0 < t) : V t ≠ 0 := by
    intro e
    have p := D t ht
    rw [e,zero_im] at p
    exact (lt_irrefl 0 p)
  have cJ : ContinuousOn J (Ioi 0) :=
    (saddleRayPoint_deriv_continuousOn hW hβ true).sub (saddleRayPoint_deriv_continuousOn hW hβ false)
  have cZ : ContinuousOn Z (Ioi 0) := by
    unfold Z saddleLaplaceScale V saddleUnitRatePhase
    exact continuousOn_const.div (by fun_prop) (fun t (ht : 0 < t) => zn t ht)
  let T (p : ℝ×ℝ) := Z p.2*(p.1:ℂ)
  have CZ : ContinuousOn (fun p : ℝ×ℝ => Z p.2) S :=
    cZ.comp continuous_snd.continuousOn (fun _ (h : _ ∈ S) => h.2)
  have ct : ContinuousOn T S :=
    CZ.mul (continuous_ofReal.comp continuous_fst).continuousOn
  have tRe (p : ℝ×ℝ) (hp : p ∈ S) : 0 < (T p).re := by
    unfold T
    rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_pos (saddleLaplaceScale_re_pos (D p.2 hp.2)) hp.1
  have cA : ContinuousOn (fun p : ℝ×ℝ => reflectionAmplitude A B b (T p)) S := by
    intro p hp
    have hr := tRe p hp
    have n : T p ≠ 0 := fun e => hr.ne' (by rw [e,zero_re])
    exact (reflectionAmplitude_differentiableAt hA hB hb hr.le n).continuousAt.comp_continuousWithinAt (ct p hp)
  have cF : ContinuousOn F S := by
    have CJ : ContinuousOn (fun p : ℝ×ℝ => J p.2) S :=
      cJ.comp continuous_snd.continuousOn (fun _ (h : _ ∈ S) => h.2)
    unfold F Function.uncurry saddleUnitRateDensity
    exact (((Continuous.continuousOn (by fun_prop)).mul (CZ.pow (N+1))).mul cA).mul CJ
  have mF : AEStronglyMeasurable F (μ.prod μ) := by
    unfold μ positiveVolume
    rw [Measure.prod_restrict]
    exact cF.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  obtain ⟨C,C₀,C₁⟩ := saddlePairSlope_envelope hW hβ
  let E := Real.exp (|Real.log A-Real.log B|/2)
  let L := E*C/r^(N+1)
  let M (p : ℝ×ℝ) := L*(gammaRadialWeight m 1 p.1*saddleMomentEnvelope m p.2)
  have iU : Integrable (gammaRadialWeight m 1) μ :=
    gammaRadialWeight_integrable (by linarith only [m₂]) one_pos
  have iM : Integrable M (μ.prod μ) :=
    (iU.mul_prod (saddleMomentEnvelope_integrable m₂)).const_mul L
  apply iM.mono' mF
  filter_upwards [ae_positive_pair] with p hp
  obtain ⟨q,t⟩ := p
  obtain ⟨hq,ht⟩ := hp
  have hpS : (q,t) ∈ S := ⟨hq,ht⟩
  have n : T (q,t) ≠ 0 := fun e => (tRe (q,t) hpS).ne' (by rw [e,zero_re])
  have B₀ : ‖reflectionAmplitude A B b (T (q,t))‖ ≤ E :=
    norm_reflectionAmplitude_le hA hB hb (tRe (q,t) hpS).le n
  have U : ‖Z t‖ ≤ (r*(1+t))⁻¹ := by
    unfold Z
    rw [norm_saddleLaplaceScale]
    exact inv_anti₀ (by positivity) (saddleUnitRatePhase_norm_ge hβ hΔ ht.le)
  have V₀ : ‖Z t‖^(N+1) ≤ ((r*(1+t))⁻¹)^(N+1) :=
    pow_le_pow_left₀ (norm_nonneg _) U _
  unfold F Function.uncurry saddleUnitRateDensity
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,norm_real,Real.norm_of_nonneg hq.le,
    norm_exp,neg_re,ofReal_re]
  change 0 < q at hq
  change 0 < t at ht
  have q₀ := mul_nonneg (pow_nonneg hq.le N) (Real.exp_pos (-q)).le
  have P₀ : 0 ≤ (r*(1+t))⁻¹ ^ (N+1) := by positivity
  have E₀ : 0 ≤ E := (Real.exp_pos _).le
  have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left V₀ q₀)
    B₀ (norm_nonneg _) (mul_nonneg q₀ P₀)) (C₁ t ht) (norm_nonneg _) (mul_nonneg (mul_nonneg q₀ P₀) E₀)
  refine h.trans_eq ?_
  unfold M L gammaRadialWeight saddleMomentEnvelope
  rw [show m-1 = (N:ℝ) by simp [m],Real.rpow_natCast,
    show m = ((N+1:ℕ):ℝ) by simp [m],Real.rpow_natCast,
    neg_one_mul,inv_pow,mul_pow]
  change _ = (E*C/r^(N+1))*(q^N*Real.exp (-q)*((1+t^(-(1/2):ℝ))/(1+t)^(N+1)))
  field_simp [rp.ne',show (1:ℝ)+t ≠ 0 by positivity] <;> ring

end GLZ.PositivePhase
