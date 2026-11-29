module

public import GLZ.SaddleRadialApplication
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pointwise positive radial projections survive integration in the
Gamma variable. The probe carrier supplies the required alternating sign. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.ExteriorGamma GLZ.GammaExpectation

private theorem positiveVolume_integral_pos {F : ℝ → ℝ} (iF : Integrable F positiveVolume)
    (p : ∀ᵐ q ∂positiveVolume, 0 < F q) : 0 < ∫ q, F q ∂positiveVolume := by
  apply (integral_pos_iff_support_of_nonneg_ae (p.mono (fun _ h => h.le)) iF).mpr
  have S : Function.support F =ᵐ[positiveVolume] (univ : Set ℝ) := by
    filter_upwards [p] with q h
    simp [Function.support,h.ne']
  rw [measure_congr S,positiveVolume,Measure.restrict_apply_univ,Real.volume_Ioi]
  simp

private theorem saddleProjection_integral_pos {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {N j : ℕ} (hj : j ≤ N/2) (hθ : (saddleValue W β).arg = saddleTarget N j)
    {F G : ℝ → ℝ → ℂ} (iF : Integrable (Function.uncurry F) (positiveVolume.prod positiveVolume))
    (eq : ∀ q t, F q t = ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*G q t)
    (p : ∀ᵐ q ∂positiveVolume, 0 < (∫ t, G q t ∂positiveVolume).re) :
    0 < (-1:ℝ)^j*(∫ q, (∫ t, F q t ∂positiveVolume) ∂positiveVolume).im := by
  let μ := positiveVolume
  let H (q : ℝ) := ∫ t, F q t ∂μ
  let K (q : ℝ) := (-1:ℝ)^j*(H q).im
  have iH : Integrable H μ := iF.integral_prod_left
  have iK : Integrable K μ := iH.im.const_mul _
  have E : (∫ q, K q ∂μ) = (-1:ℝ)^j*(∫ q, H q ∂μ).im := by
    unfold K
    rw [integral_const_mul]
    change _ * (∫ q, RCLike.im (H q) ∂μ) = _
    rw [integral_im iH] <;> rfl
  change 0 < (-1:ℝ)^j*(∫ q, H q ∂μ).im
  rw [← E]
  apply positiveVolume_integral_pos iK
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi,p] with q (hq : 0 < q) pq
  let C := saddleValue W β
  let A := ‖saddlePairScale W β‖/‖C‖^(N+1)
  let r := q^N*Real.exp (-q)*A
  let X := ∫ t, G q t ∂μ
  have Ap : 0 < A := div_pos (norm_pos_iff.mpr (saddlePairScale_ne hβ))
    (pow_pos (saddleValue_norm_pos W hβ) _)
  have rp : 0 < r := mul_pos (mul_pos (pow_pos hq _) (Real.exp_pos _)) Ap
  have f : H q = ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*X := by
    unfold H X
    simp_rw [eq]
    rw [integral_const_mul]
  have e : (q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N =
      ((r*(-1:ℝ)^j:ℝ):ℂ)*I := by
    rw [saddleMomentCarrier_probe hβ hj hθ]
    simp only [r,A,ofReal_mul,ofReal_neg,ofReal_one,ofReal_pow,ofReal_exp]
    ring
  have s : ((-1:ℝ)^j)^2 = 1 := by
    rw [← pow_mul,mul_comm j 2,pow_mul,neg_sq,one_pow,one_pow]
  change 0 < (-1:ℝ)^j*(H q).im
  rw [f,e,mul_assoc,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,I_mul_im,
    show (-1:ℝ)^j*(r*(-1:ℝ)^j*X.re) = ((-1:ℝ)^j)^2*(r*X.re) by ring,s,one_mul]
  exact mul_pos rp pq

private theorem saddleNormalized_slice {W β q : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    (hq : 0 < q) {N : ℕ} {F G : ℝ → ℂ} (iF : Integrable F positiveVolume)
    (e : ∀ t, F t = ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*G t) :
    Integrable G positiveVolume := by
  let S := (q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N
  have k : saddleMomentCarrier W β N ≠ 0 := by
    unfold saddleMomentCarrier saddleLaplaceScale
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero I_ne_zero (norm_pos_iff.mp (saddleValue_norm_pos W hβ))))
      (saddlePairScale_ne hβ)
  have n : S ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hq.ne')) (Complex.exp_ne_zero _)) k
  apply (iF.const_mul S⁻¹).congr
  filter_upwards [] with t
  change S⁻¹*F t = G t
  rw [e,← mul_assoc,inv_mul_cancel₀ n,one_mul]

theorem schlafli_saddleProbe_sign {A B b β : ℝ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hν : reflectionNu A B b = Real.cos β)
    {N j : ℕ} (hN : 400 ≤ N) (hj : j ≤ N/2)
    (harg : (saddleValue (reflectionClock A B b) β).arg = saddleTarget N j)
    (hL : 23 ≤ saddleLambda (reflectionClock A B b) ((N:ℝ)+1) β)
    (hW₂ : reflectionClock A B b ≤ 2)
    (hgap : Real.pi/4 < (saddleValue (reflectionClock A B b) β).arg → Real.pi/2 ≤ reflectionShift A b) :
    0 < (-1:ℝ)^j*(schlafliMoment A B b N).im := by
  let W := reflectionClock A B b
  let Δ := reflectionShift A b
  let C := saddleValue W β
  have hA := hB.trans hAB
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
  have hΔ : 0 < Δ := by unfold Δ reflectionShift; positivity
  have n : 1 ≤ N := by omega
  have mass : 0 < gammaRadialMass (1/2) ((N:ℝ)+1) :=
    gammaRadialMass_pos (by norm_num) (by positivity)
  let X := saddleUnitRateDensity A B b 0 N hW hβ
  let R := saddleNormalizedDensity A B b 0 N hW hβ
  let K := saddleCoupledFactor W β Δ
  let H (q t : ℝ) := R q t*(if C.arg ≤ Real.pi/4 then K q t else 1)
  let μ := positiveVolume
  have ae : ∀ᵐ q ∂μ, 0 < q :=
    ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi
  have normA (q : ℝ) :
      0 < ‖saddleAmplitude A B C.arg (Δ/b) (b*q/‖C‖)‖ :=
    norm_pos_iff.mpr (saddleAmplitude_nonzero A B C.arg (Δ/b) (b*q/‖C‖))
  by_cases hs : C.arg ≤ Real.pi/4
  · let F (q t : ℝ) := X q t*K q t
    let G (q t : ℝ) := R q t*K q t
    have e (q t : ℝ) : F q t = ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*G q t := by
      unfold F X G R
      rw [saddleUnitRateDensity_factor]
      ring
    have iF : Integrable (Function.uncurry F) (μ.prod μ) :=
      saddleCoupledDensity_integrable hA hB hb hΔ.le hW hβ n
    rw [schlafliMoment_eq_unit_rate_coupled hB hAB hb hβ hν n]
    apply saddleProjection_integral_pos hβ hj harg iF e
    filter_upwards [ae,iF.prod_right_ae] with q hq i
    have iG : IntegrableOn (G q) (Ioi 0) := saddleNormalized_slice hβ hq i (e q)
    have I : IntegrableOn (H q) (Ioi 0) := by simpa only [H,if_pos hs] using iG
    have M := saddleUnshiftedRadial_projection hA hB hb hΔ hW hβ hq hN hL I
    change (1/50)*‖saddleAmplitude A B C.arg (Δ/b) (b*q/‖C‖)‖*gammaRadialMass (1/2) ((N:ℝ)+1) ≤
      (∫ t, H q t ∂μ).re at M
    have E : H q = G q := by funext t; simp only [H,G,if_pos hs]
    rw [E] at M
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 1/50) (normA q)) mass).trans_le M
  · let Y := saddleUnitRateDensity A B b Δ N hW hβ
    let T := saddleNormalizedDensity A B b Δ N hW hβ
    let F (q t : ℝ) := X q t-Y q t
    let G (q t : ℝ) := R q t-T q t
    have e (q t : ℝ) : F q t = ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*G q t := by
      unfold F X Y G R T
      rw [saddleUnitRateDensity_factor,saddleUnitRateDensity_factor,mul_sub]
    have iX : Integrable (Function.uncurry X) (μ.prod μ) := saddleUnitRateDensity_integrable hA hB hb le_rfl hW hβ n
    have iY : Integrable (Function.uncurry Y) (μ.prod μ) := saddleUnitRateDensity_integrable hA hB hb hΔ.le hW hβ n
    have iF : Integrable (Function.uncurry F) (μ.prod μ) := iX.sub iY
    rw [schlafliMoment_eq_unit_rate_separate hB hAB hb hβ hν n]
    apply saddleProjection_integral_pos hβ hj harg iF e
    filter_upwards [ae,iX.prod_right_ae,iY.prod_right_ae] with q hq ix iy
    have iR : IntegrableOn (R q) (Ioi 0) :=
      saddleNormalized_slice hβ hq ix (saddleUnitRateDensity_factor A B b 0 N hW hβ q)
    have iT : IntegrableOn (T q) (Ioi 0) :=
      saddleNormalized_slice hβ hq iy (saddleUnitRateDensity_factor A B b Δ N hW hβ q)
    have I : IntegrableOn (H q) (Ioi 0) := by simpa only [H,if_neg hs,mul_one] using iR
    have M := saddleUnshiftedRadial_projection hA hB hb hΔ hW hβ hq hN hL I
    change (1/50)*‖saddleAmplitude A B C.arg (Δ/b) (b*q/‖C‖)‖*gammaRadialMass (1/2) ((N:ℝ)+1) ≤
      (∫ t, H q t ∂μ).re at M
    have E : H q = R q := by funext t; simp only [H,if_neg hs,mul_one]
    rw [E] at M
    have g : Real.pi/4 < C.arg := lt_of_not_ge hs
    have B := saddleReflectedRadial_projection hA hB hb (hgap g) hW hW₂ hβ hq hN hL g iT
    have z := (re_le_norm _).trans B
    change (∫ t, T q t ∂μ).re ≤
      (1/1000)*‖saddleAmplitude A _ C.arg (Δ/b) (b*q/‖C‖)‖*gammaRadialMass (1/2) ((N:ℝ)+1) at z
    have mp := mul_pos (normA q) mass
    change 0 < (∫ t, (R q t-T q t) ∂μ).re
    rw [integral_sub (show Integrable (R q) μ from iR) (show Integrable (T q) μ from iT),sub_re]
    nlinarith only [M,z,mp]

end GLZ.PositivePhase
