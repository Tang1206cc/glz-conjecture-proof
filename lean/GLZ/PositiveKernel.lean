module

public import GLZ.PositiveExteriorProjection
public import GLZ.PositiveGammaWeight
import Mathlib.Analysis.Real.Pi.Bounds

/-! The exact positive projection uses the Schläfli contour kernel,
with a real Gamma weight and one explicit exponential reflection factor. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.Binet GLZ.ExteriorGamma

noncomputable def schlafliAction (ν : ℝ) (z : ℂ) : ℂ :=
  2*(Complex.sinh z-(ν:ℂ)*z)

noncomputable def schlafliContour (ν t : ℝ) : ℂ :=
  (∫ v in Iic (0:ℝ), Complex.exp ((t:ℂ)*schlafliAction ν (v:ℂ)))+
    (∫ δ in Icc (0:ℝ) (Real.pi/2), Complex.exp ((t:ℂ)*schlafliAction ν ((δ:ℂ)*I)))*I+
    (∫ v in Ioi (0:ℝ), Complex.exp ((t:ℂ)*schlafliAction ν ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)))

noncomputable def reflectionRadialWeight (A B b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t^N*gammaWeight (A*b) (B*b) t*Real.exp (-reflectionClock A B b*t)

noncomputable def schlafliMoment (A B b : ℝ) (N : ℕ) : ℂ :=
  ∫ t, (reflectionRadialWeight A B b N t:ℂ)*
    (1-Complex.exp (I*(reflectionShift A b:ℂ)*(t:ℂ)))*
    schlafliContour (reflectionNu A B b) t ∂positiveVolume

theorem reflectionAmplitude_ofReal {A B b t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (ht : 0 < t) :
    reflectionAmplitude A B b (t:ℂ) = (gammaWeight (A*b) (B*b) t:ℂ) := by
  unfold reflectionAmplitude gammaWeight logGammaWeight
  rw [← ofReal_mul,scaleStirling_eq_exp_moments hA hB (by simpa only [ofReal_re] using mul_pos hb ht)]
  simp only [← ofReal_mul,moment_ofReal,ofReal_exp,ofReal_sub,mul_assoc]

private theorem reflection_density_schlafli {A B b t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (ht : 0 < t) (N : ℕ) (z : ℂ) :
    scaledReflectionDensity A B b N 1 t (z-((Real.pi/2:ℝ):ℂ)*I) =
      (reflectionRadialWeight A B b N t:ℂ)*
      (1-Complex.exp (I*(reflectionShift A b:ℂ)*(t:ℂ)))*
      Complex.exp ((t:ℂ)*schlafliAction (reflectionNu A B b) z) := by
  let C := complexReflectionPhase A B b (z-((Real.pi/2:ℝ):ℂ)*I)
  let Δ : ℂ := reflectionShift A b
  have action : I*C*(t:ℂ) = ((-reflectionClock A B b*t:ℝ):ℂ)+
      (t:ℂ)*schlafliAction (reflectionNu A B b) z := by
    unfold C
    rw [complexReflectionPhase_shift,← mul_assoc I I,← pow_two,I_sq]
    unfold schlafliAction
    push_cast
    ring
  simp only [scaledReflectionDensity,mul_one,one_mul,neg_mul,neg_neg]
  change (t:ℂ)^N*reflectionAmplitude A B b (t:ℂ)*
    (Complex.exp (I*C*(t:ℂ))-Complex.exp (I*(C+Δ)*(t:ℂ))) = _
  rw [show I*(C+Δ)*(t:ℂ) = I*C*(t:ℂ)+I*Δ*(t:ℂ) by ring,
    Complex.exp_add,action,Complex.exp_add,reflectionAmplitude_ofReal hA hB hb ht]
  simp only [reflectionRadialWeight,ofReal_mul,ofReal_pow,ofReal_exp,Δ]
  ring

theorem brokenContourMoment_eq_schlafli {A B b : ℝ} (hB : 0 < B) (hAB : B < A)
    (hb : 0 < b) (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N) :
    brokenContourMoment A B b N 1 = schlafliMoment A B b N := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let L (v : ℝ) := shiftedPoint v 0
  let M := shiftedPoint 0
  let R := Complex.ofReal
  let T := Icc (0:ℝ) (Real.pi/2)
  let F (t : ℝ) (z : ℂ) := scaledReflectionDensity A B b N 1 t z
  have ap := hB.trans hAB
  have np : 0 < ν := by unfold ν reflectionNu; positivity
  have wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  have br : 0 ≤ ((-I)*(1:ℂ)).re := by simp
  have C (u : ℂ) : ((-I)*(1:ℂ)*u).re = u.im := by simp [mul_re]
  have cL : Continuous L := by unfold L shiftedPoint; fun_prop
  have cM : Continuous M := by unfold M shiftedPoint; fun_prop
  have rateL (v : ℝ) (hv : v ∈ Iic (0:ℝ)) :
      W+2*(1-ν)*|v| ≤ ((-I*1)*complexReflectionPhase A B b (L v)).re := by
    rw [C]
    exact shifted_left_im_lower hv
  have rateM (v : ℝ) (hv : v ∈ T) :
      W/2+(W/4)*|v| ≤ ((-I*1)*complexReflectionPhase A B b (M v)).re := by
    rw [C,shifted_bridge_im]
    have h : |v| ≤ 2 := by rw [abs_of_nonneg hv.1]; linarith [hv.2,Real.pi_lt_four]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ W/4)]
  have rateR (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      W+2*ν*|v| ≤ ((-I*1)*complexReflectionPhase A B b (R v)).re := by
    rw [C,shifted_right_im,abs_of_pos hv]
  have iL := scaledContour_integrable ap hB hb hN (s := 1) (by simp) one_ne_zero br cL
    measurableSet_Iic wp (by linarith : 0 < 2*(1-ν)) rateL
  have iM := scaledContour_integrable ap hB hb hN (s := 1) (by simp) one_ne_zero br cM
    measurableSet_Icc (half_pos wp) (by positivity : 0 < W/4) rateM
  have iR := scaledContour_integrable ap hB hb hN (s := 1) (by simp) one_ne_zero br continuous_ofReal
    measurableSet_Ioi wp (by positivity : 0 < 2*ν) rateR
  let l (t : ℝ) := ∫ v in Iic (0:ℝ), F t (L v)
  let m (t : ℝ) := ∫ v in T, F t (M v)
  let r (t : ℝ) := ∫ v in Ioi (0:ℝ), F t (R v)
  have il : Integrable l positiveVolume := iL.integral_prod_right
  have im : Integrable m positiveVolume := iM.integral_prod_right
  have ir : Integrable r positiveVolume := iR.integral_prod_right
  change scaledContourIntegral A B b N 1 L (Iic 0)+
    scaledContourIntegral A B b N 1 M T*I+
    scaledContourIntegral A B b N 1 R (Ioi 0) = _
  have swapL : scaledContourIntegral A B b N 1 L (Iic 0) =
      ∫ t, l t ∂positiveVolume := integral_integral_swap iL
  have swapM : scaledContourIntegral A B b N 1 M T =
      ∫ t, m t ∂positiveVolume := integral_integral_swap iM
  have swapR : scaledContourIntegral A B b N 1 R (Ioi 0) =
      ∫ t, r t ∂positiveVolume := integral_integral_swap iR
  rw [swapL,swapM,swapR]
  have combine := integral_add (il.add (im.mul_const I)) ir
  change (∫ t, (l t+m t*I)+r t ∂positiveVolume) =
    (∫ t, l t+m t*I ∂positiveVolume)+(∫ t, r t ∂positiveVolume) at combine
  rw [← integral_mul_const,← integral_add il (im.mul_const I),← combine]
  unfold schlafliMoment
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi]
    with t (ht : 0 < t)
  let D := (reflectionRadialWeight A B b N t:ℂ)*(1-Complex.exp (I*(reflectionShift A b:ℂ)*(t:ℂ)))
  let G (z : ℂ) := Complex.exp ((t:ℂ)*schlafliAction ν z)
  have K (z : ℂ) : F t (z-((Real.pi/2:ℝ):ℂ)*I) = D*G z :=
    reflection_density_schlafli ap hB hb ht N z
  have eL (v : ℝ) : F t (L v) = D*G (v:ℂ) := by
    simpa only [L,shiftedPoint,ofReal_zero,zero_mul,add_zero] using K (v:ℂ)
  have eM (v : ℝ) : F t (M v) = D*G ((v:ℂ)*I) := by
    simpa only [M,shiftedPoint,ofReal_zero,zero_add] using K ((v:ℂ)*I)
  have eR (v : ℝ) : F t (R v) = D*G ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I) := by
    simpa only [add_sub_cancel_right] using K ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)
  change l t+m t*I+r t = D*schlafliContour ν t
  simp only [l,m,r,eL,eM,eR,integral_const_mul,schlafliContour,G,T]
  ring

theorem pencil_eq_schlafli_projection {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hν : reflectionNu (a-1) (1-a⁻¹) b < 1)
    (d : ℕ) {e : ℕ} (he : e ≤ 1) (hN : 2 ≤ 2*d+e) :
    let c := a/(a-1)^2
    let A := a-1
    let B := 1-a⁻¹
    let N := 2*d+e
    normalizedExteriorPencil N c b = b^N*reflectionConstant A B b*(schlafliMoment A B b N).im := by
  obtain ⟨bp,ba⟩ := reflection_parameters_ordered ha
  have h := pencil_eq_broken_projection ha hb hν d he hN
  dsimp only at h ⊢
  rw [brokenContourMoment_eq_schlafli bp ba hb hν hN] at h
  exact h

end GLZ.PositivePhase
