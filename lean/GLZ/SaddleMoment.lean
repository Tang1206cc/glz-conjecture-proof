module

public import GLZ.SaddleContourIntegrable
public import GLZ.PositiveRay
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini gives the exact positive-axis moment as an integral of the
paired saddle Jacobian against two reflected Laplace transforms. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.ExteriorGamma GLZ.GammaExpectation

noncomputable def saddleMomentEnvelope (m t : ℝ) : ℝ :=
  (1+t^(-(1/2):ℝ))/(1+t)^m

theorem saddleMomentEnvelope_integrable {m : ℝ} (hm : 2 ≤ m) :
    Integrable (saddleMomentEnvelope m) positiveVolume := by
  have c : ContinuousOn (saddleMomentEnvelope m) (Ioi 0) := by
    unfold saddleMomentEnvelope
    have a : ContinuousOn (fun t : ℝ => t^(-(1/2):ℝ)) (Ioi (0:ℝ)) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))).continuousWithinAt
    have b : ContinuousOn (fun t : ℝ => (1+t)^m) (Ioi (0:ℝ)) := by
      intro t (ht : 0 < t)
      exact (Real.continuousAt_rpow_const (1+t) _ (Or.inl (by positivity))).comp_continuousWithinAt
        (by fun_prop)
    exact (continuousOn_const.add a).div b (fun t (ht : 0 < t) => (Real.rpow_pos_of_pos (by positivity) _).ne')
  have L : IntegrableOn (saddleMomentEnvelope m) (Ioo 0 1) := by
    have E := ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num :
      (-1:ℝ) < -(1/2:ℝ))).const_mul (2:ℝ)
    apply E.mono' ((c.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with t ht
    have P := Real.rpow_nonneg ht.1.le (-(1/2):ℝ)
    have R : 1 ≤ t^(-(1/2):ℝ) := by
      rw [Real.rpow_neg ht.1.le,one_le_inv₀ (Real.rpow_pos_of_pos ht.1 _)]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num : (0:ℝ) ≤ 1/2)
    have Q : 1 ≤ (1+t)^m := Real.one_le_rpow (by linarith only [ht.1]) (by linarith)
    rw [saddleMomentEnvelope,Real.norm_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) Q).trans ?_
    linarith only [R]
  have R : IntegrableOn (saddleMomentEnvelope m) (Ioi 1) := by
    have E := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)).const_mul (2:ℝ)
    have sub : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
    apply E.mono' ((c.mono sub).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    have h : 1 < t := ht
    have p := zero_lt_one.trans h
    have P : t^(-(1/2):ℝ) ≤ 1 := by
      rw [Real.rpow_neg p.le,inv_le_one₀ (Real.rpow_pos_of_pos p _)]
      exact Real.one_le_rpow h.le (by norm_num)
    have D : t^2 ≤ (1+t)^m := by
      rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow p.le (by linarith) (by norm_num : (0:ℝ) ≤ 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hm)
    have E : t^(-2:ℝ) = (t^2)⁻¹ := by rw [Real.rpow_neg p.le,Real.rpow_two]
    rw [saddleMomentEnvelope,Real.norm_of_nonneg (by positivity),E,← div_eq_mul_inv]
    exact div_le_div₀ (by norm_num) (by linarith only [P]) (pow_pos p _) D
  have C : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact h.1
      · linarith
  change IntegrableOn (saddleMomentEnvelope m) (Ioi (0:ℝ))
  rw [C,integrableOn_union]
  exact ⟨(integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr L,R⟩

private noncomputable def reflectionSaddleDensity (A B b : ℝ) (N : ℕ) {W β : ℝ}
    (hW : 0 < W) (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (q t : ℝ) : ℂ :=
  (q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)*
    (1-Complex.exp (I*(reflectionShift A b:ℂ)*(q:ℂ)))*saddleContourRayDensity hW hβ q t

private theorem norm_saddle_ray_exp (W β q t : ℝ) :
    ‖Complex.exp (I*(q:ℂ)*saddleValue W β*((1+t:ℝ):ℂ))‖ = Real.exp (-(W*(1+t))*q) := by
  rw [norm_exp]
  congr 1
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,
    one_mul,zero_sub,saddleValue_im]
  ring

private theorem reflectionSaddleDensity_integrable {A B b W β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (Function.uncurry (reflectionSaddleDensity A B b N hW hβ))
      (positiveVolume.prod positiveVolume) := by
  obtain ⟨M,M₀,M₁⟩ := saddlePairSlope_envelope hW hβ
  let D := Real.exp (|Real.log A-Real.log B|/2)
  let m : ℝ := (N:ℝ)+1
  let μ := positiveVolume
  let S := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let F := Function.uncurry (reflectionSaddleDensity A B b N hW hβ)
  let E (p : ℝ×ℝ) := (2*D*M*(1+p.2^(-(1/2):ℝ)))*
    gammaRadialWeight m (W*(1+p.2)) p.1
  have m₂ : 2 ≤ m := by dsimp [m]; exact_mod_cast (show 2 ≤ N+1 by omega)
  have m₀ : 0 < m := by linarith only [m₂]
  have ME : AEStronglyMeasurable E (μ.prod μ) := by
    have C : ContinuousOn E S := by
      intro p hp
      have q : 0 < p.1 := hp.1
      have t : 0 < p.2 := hp.2
      have a : ContinuousAt (fun p : ℝ×ℝ => p.1^(m-1)) p :=
        (Real.continuousAt_rpow_const p.1 _ (Or.inl q.ne')).comp continuous_fst.continuousAt
      have b : ContinuousAt (fun p : ℝ×ℝ => p.2^(-(1/2):ℝ)) p :=
        (Real.continuousAt_rpow_const p.2 _ (Or.inl t.ne')).comp continuous_snd.continuousAt
      have c : ContinuousAt (fun p : ℝ×ℝ => Real.exp (-(W*(1+p.2))*p.1)) p := by fun_prop
      unfold E gammaRadialWeight
      exact (((continuousAt_const.add b).const_mul (2*D*M)).mul (a.mul c)).continuousWithinAt
    unfold μ positiveVolume
    rw [Measure.prod_restrict]
    exact C.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have ei : Integrable E (μ.prod μ) := by
    apply (integrable_prod_iff' ME).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
      unfold E
      change Integrable (fun q => (2*D*M*(1+t^(-(1/2):ℝ)))*gammaRadialWeight m (W*(1+t)) q) μ
      exact (gammaRadialWeight_integrable m₀ (show 0 < W*(1+t) by positivity)).const_mul _
    · have ee := (saddleMomentEnvelope_integrable m₂).const_mul (2*D*M*gammaRadialMass m W)
      apply ee.congr
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
      have pn : 0 ≤ t^(-(1/2):ℝ) := Real.rpow_nonneg ht.le _
      have eq : (∫ q, ‖E (q,t)‖ ∂μ) =
          (2*D*M*(1+t^(-(1/2):ℝ)))*gammaRadialMass m (W*(1+t)) := by
        have k : (fun q => ‖E (q,t)‖) =ᵐ[μ] fun q =>
            (2*D*M*(1+t^(-(1/2):ℝ)))*gammaRadialWeight m (W*(1+t)) q := by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with q (hq : 0 < q)
          unfold E gammaRadialWeight
          rw [Real.norm_of_nonneg (by dsimp [D]; positivity)]
        rw [integral_congr_ae k,integral_const_mul]
        unfold μ positiveVolume
        rw [
          integral_gammaRadialWeight m₀ (show 0 < W*(1+t) by positivity)]
      rw [eq]
      unfold saddleMomentEnvelope gammaRadialMass
      rw [Real.mul_rpow hW.le (by positivity : 0 ≤ 1+t)]
      ring
  have cJ : ContinuousOn (saddlePairSlope hW hβ) (Ioi 0) :=
    (saddleRayPoint_deriv_continuousOn hW hβ true).sub (saddleRayPoint_deriv_continuousOn hW hβ false)
  have cA : ContinuousOn (fun q : ℝ => reflectionAmplitude A B b (q:ℂ)) (Ioi 0) := by
    intro q (hq : 0 < q)
    exact ((reflectionAmplitude_differentiableAt hA hB hb
      (by simpa only [ofReal_re] using hq.le) (ofReal_ne_zero.mpr hq.ne')).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have cF : ContinuousOn F S := by
    have CA : ContinuousOn (fun p : ℝ×ℝ => reflectionAmplitude A B b (p.1:ℂ)) S :=
      cA.comp continuous_fst.continuousOn (fun _ h => h.1)
    have CJ : ContinuousOn (fun p : ℝ×ℝ => saddlePairSlope hW hβ p.2) S :=
      cJ.comp continuous_snd.continuousOn (fun _ h => h.2)
    unfold F Function.uncurry reflectionSaddleDensity saddleContourRayDensity
    exact (((Continuous.continuousOn (by fun_prop)).mul CA).mul
      (Continuous.continuousOn (by fun_prop))).mul ((Continuous.continuousOn (by fun_prop)).mul CJ)
  have MF : AEStronglyMeasurable F (μ.prod μ) := by
    unfold μ positiveVolume
    rw [Measure.prod_restrict]
    exact cF.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  apply ei.mono' MF
  filter_upwards [ae_positive_pair] with p hp
  obtain ⟨q,t⟩ := p
  obtain ⟨hq,ht⟩ := hp
  change 0 < q at hq
  change 0 < t at ht
  have body := norm_reflectionAmplitude_le hA hB hb
    (by simpa only [ofReal_re] using hq.le) (ofReal_ne_zero.mpr hq.ne')
  have osc : ‖1-Complex.exp (I*(reflectionShift A b:ℂ)*(q:ℂ))‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_exp]
    norm_num [mul_re,mul_im]
  unfold F Function.uncurry reflectionSaddleDensity saddleContourRayDensity
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hq.le,norm_saddle_ray_exp]
  have D₀ : 0 ≤ D := (Real.exp_pos _).le
  have l := mul_le_mul (mul_le_mul_of_nonneg_left body (pow_nonneg hq.le N)) osc
    (norm_nonneg _) (mul_nonneg (pow_nonneg hq.le N) D₀)
  have r := mul_le_mul_of_nonneg_left (M₁ t ht) (Real.exp_pos (-(W*(1+t))*q)).le
  refine (mul_le_mul l r (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (mul_nonneg (mul_nonneg (pow_nonneg hq.le N) D₀) (by norm_num))).trans_eq ?_
  unfold E gammaRadialWeight
  rw [show m-1 = (N:ℝ) by simp [m],Real.rpow_natCast]
  dsimp only [Prod.fst,Prod.snd,D]
  ring

private theorem reflectionRayIntegral_integrable {A B b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (N : ℕ) {C : ℂ} (hC : 0 < C.im) :
    IntegrableOn (fun q : ℝ => (q:ℂ)^N*Complex.exp ((I*C)*(q:ℂ))*
      reflectionAmplitude A B b (q:ℂ)) (Ioi 0) := by
  have z : 0 < ((-(I*C))*1).re := by simpa only [mul_one,neg_re,mul_re,I_re,I_im,zero_mul,
    one_mul,zero_sub,neg_neg] using hC
  have e := rotatedIntegrand_integrable (f := reflectionAmplitude A B b)
    (df := @reflectionAmplitude_differentiableAt A B b hA hB hb)
    (bf := @norm_reflectionAmplitude_le A B b hA hB hb)
    N (z := 1) (w := -(I*C)) (by simp) one_ne_zero z
  have eq : rotatedIntegrand (reflectionAmplitude A B b) N (-(I*C)) 1 =
      fun q : ℝ => (q:ℂ)^N*Complex.exp ((I*C)*(q:ℂ))*reflectionAmplitude A B b (q:ℂ) := by
    funext q
    simp only [rotatedIntegrand,mul_one,one_mul,neg_neg]
  rwa [eq] at e

theorem schlafliMoment_eq_saddle_transform {A B b β : ℝ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hν : reflectionNu A B b = Real.cos β)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := reflectionClock A B b
    let hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
    let C := saddleValue W β
    schlafliMoment A B b N =
      ∫ t, saddlePairSlope hW hβ t*
        (reflectionRayIntegral A B b N (C*((1+t:ℝ):ℂ))-
          reflectionRayIntegral A B b N (C*((1+t:ℝ):ℂ)+(reflectionShift A b:ℂ))) ∂positiveVolume := by
  let W := reflectionClock A B b
  have hW : 0 < W := reflectionClock_pos hB hAB hb (by rw [hν]; exact Real.cos_le_one β)
  let C := saddleValue W β
  let Δ : ℂ := reflectionShift A b
  let μ := positiveVolume
  let F := reflectionSaddleDensity A B b N hW hβ
  have ap := hB.trans hAB
  have iF := reflectionSaddleDensity_integrable ap hB hb hW hβ hN
  calc
    schlafliMoment A B b N = ∫ q, (∫ t, F q t ∂μ) ∂μ := by
      unfold schlafliMoment
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with q (hq : 0 < q)
      have e := schlafli_eq_saddle_ray hW hβ hq (saddleContourRayDensity_integrable hW hβ hq)
      rw [show (∫ t, F q t ∂μ) = (q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)*
        (1-Complex.exp (I*Δ*(q:ℂ)))*(∫ t in Ioi (0:ℝ), saddleContourRayDensity hW hβ q t)
        by unfold F reflectionSaddleDensity μ positiveVolume; rw [integral_const_mul]]
      rw [← e,reflectionAmplitude_ofReal ap hB hb hq,hν,reflectionRadialWeight,ofReal_mul,ofReal_mul,ofReal_pow]
      ring
    _ = ∫ t, (∫ q, F q t ∂μ) ∂μ := integral_integral_swap iF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
      let V := C*((1+t:ℝ):ℂ)
      let G (v : ℂ) (q : ℝ) := (q:ℂ)^N*Complex.exp ((I*v)*(q:ℂ))*reflectionAmplitude A B b (q:ℂ)
      have hp : 0 < V.im := by
        unfold V C
        rw [mul_im,ofReal_im,ofReal_re,saddleValue_im,mul_zero,zero_add]
        positivity
      have hq : 0 < (V+Δ).im := by simpa only [Δ,add_im,ofReal_im,add_zero] using hp
      have e (q : ℝ) : F q t = saddlePairSlope hW hβ t*(G V q-G (V+Δ) q) := by
        unfold F reflectionSaddleDensity saddleContourRayDensity G V
        rw [show I*(C*((1+t:ℝ):ℂ)+Δ)*(q:ℂ) = I*(q:ℂ)*C*((1+t:ℝ):ℂ)+I*Δ*(q:ℂ) by ring,
          Complex.exp_add,show I*(C*((1+t:ℝ):ℂ))*(q:ℂ) = I*(q:ℂ)*C*((1+t:ℝ):ℂ) by ring]
        ring
      simp_rw [e]
      have g₀ : Integrable (G V) μ := reflectionRayIntegral_integrable ap hB hb N hp
      have g₁ : Integrable (G (V+Δ)) μ := reflectionRayIntegral_integrable ap hB hb N hq
      rw [integral_const_mul,integral_sub g₀ g₁]
      <;> rfl

end GLZ.PositivePhase
