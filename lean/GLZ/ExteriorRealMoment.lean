module

public import GLZ.ImaginaryMoment
public import GLZ.NegativeExteriorSaddle
public import GLZ.PositiveKernel
public import GLZ.GammaCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! For a real exterior argument the two Gamma branches are related by
swapping the two integration variables. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set Filter MeasureTheory GLZ.WaveNodes GLZ.PositivePhase GLZ.Binet

noncomputable def realMomentDensity (A B : ℝ) (d e : ℕ) (b : ℝ) (p : ℝ×ℝ) : ℂ :=
  (nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
    doubleKernel A B p.1 p.2 ((b*geometricMean p:ℝ):ℂ)

noncomputable def realMoment (A B : ℝ) (d e : ℕ) (b : ℝ) : ℂ :=
  ∫ p, realMomentDensity A B d e b p ∂positiveVolume.prod positiveVolume

theorem realMomentDensity_measurable (A B : ℝ) (d e : ℕ) (b : ℝ) :
    Measurable (realMomentDensity A B d e b) := by
  apply gammaMomentDensity_measurable
  unfold geometricMean
  fun_prop

theorem realMomentDensity_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hs : kernelRate A B (2*b) < 1) (d e : ℕ) :
    Integrable (realMomentDensity A B d e b) (positiveVolume.prod positiveVolume) := by
  apply gammaMomentDensity_integrable hA hB hb hs d e
  · unfold geometricMean
    fun_prop
  · intro p p₁ p₂
    rw [norm_real,Real.norm_of_nonneg (by unfold geometricMean; positivity)]

private theorem doubleKernel_swap_neg (A B X Y : ℝ) (z : ℂ) :
    doubleKernel A B X Y (-z) = doubleKernel B A Y X z := by
  unfold doubleKernel
  simp only [mul_neg,neg_neg,mul_comm]

theorem exteriorIntegral_real {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hQ : kernelRate (a-1) (1-a⁻¹) (2*b) < 1) (d e : ℕ) :
    let A := a-1
    let B := 1-a⁻¹
    exteriorIntegral a d e (b:ℂ) = ((b:ℂ)^e/2)*(realMoment A B d e b+(-1:ℂ)^e*realMoment B A d e b) := by
  let A := a-1
  let B := 1-a⁻¹
  let F := realMomentDensity A B d e b
  let G := realMomentDensity B A d e b
  let μ := positiveVolume
  let S := (fun p : ℝ×ℝ => G p.swap)
  have hA : 0 < A := sub_pos.mpr ha
  have hB : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hR : kernelRate B A (2*b) < 1 := by
    have E : kernelRate B A (2*b) = kernelRate A B (2*b) := by unfold kernelRate; ring
    rw [E]
    exact hQ
  have iF : Integrable F (μ.prod μ) := realMomentDensity_integrable hA hB hb hQ d e
  have iG : Integrable G (μ.prod μ) := realMomentDensity_integrable hB hA hb hR d e
  have iS : Integrable S (μ.prod μ) := iG.swap
  have E (p : ℝ×ℝ) :
      (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument (b:ℂ) p)^e*
        ((doubleKernel A B p.1 p.2 (exteriorArgument (b:ℂ) p)+
          (-1:ℂ)^e*doubleKernel A B p.1 p.2 (-exteriorArgument (b:ℂ) p))/2) =
        ((b:ℂ)^e/2)*(F p+(-1:ℂ)^e*S p) := by
    have k : exteriorArgument (b:ℂ) p = ((b*geometricMean p:ℝ):ℂ) := by
      unfold exteriorArgument geometricMean
      simp only [ofReal_mul]
    have g : geometricMean p.swap = geometricMean p := by unfold geometricMean; exact mul_comm _ _
    rw [k,doubleKernel_swap_neg,ofReal_mul,mul_pow]
    unfold F S G realMomentDensity
    rw [g]
    dsimp only [Prod.swap]
    simp only [ofReal_mul] <;> ring
  change (∫ p, (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument (b:ℂ) p)^e*
    ((doubleKernel A B p.1 p.2 (exteriorArgument (b:ℂ) p)+
      (-1:ℂ)^e*doubleKernel A B p.1 p.2 (-exteriorArgument (b:ℂ) p))/2)
    ∂μ.prod μ) = _
  simp_rw [E]
  rw [integral_const_mul,integral_add iF (iS.const_mul _),integral_const_mul,
    show (∫ p, S p ∂μ.prod μ) = ∫ p, G p ∂μ.prod μ from integral_prod_swap G]
  rfl

noncomputable def realExteriorDensity (A B b : ℝ) (N : ℕ) (q u : ℝ) : ℂ :=
  (q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)*
    Complex.exp (-(q:ℂ)*((realReflectionPhase A B b u:ℂ)-((Real.pi*A*b:ℝ):ℂ)*I))

theorem realExteriorDensity_im {A B b q : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hq : 0 < q) (N : ℕ) (u : ℝ) :
    ((realExteriorDensity A B b N q u).im:ℂ) =
      (q:ℂ)^N*scaleStirling A B ((b*q:ℝ):ℂ)*Complex.exp ((-q*realReflectionPhase A B b u:ℝ):ℂ)*
        Complex.sin ((Real.pi*A*b*q:ℝ):ℂ) := by
  let x := realReflectionPhase A B b u
  let y := Real.pi*A*b
  have e : -(q:ℂ)*((x:ℂ)-(y:ℂ)*I) = ((-q*x:ℝ):ℂ)+((q*y:ℝ):ℂ)*I := by push_cast; ring
  have R : scaleStirling A B ((b*q:ℝ):ℂ) = (gammaWeight (A*b) (B*b) q:ℂ) := by
    rw [ofReal_mul]
    exact reflectionAmplitude_ofReal hA hB hb hq
  unfold realExteriorDensity
  rw [reflectionAmplitude_ofReal hA hB hb hq,R,e]
  rw [← ofReal_pow,← ofReal_mul,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,Complex.exp_im]
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,zero_mul,
    sub_zero,zero_add,add_zero]
  simp only [← ofReal_sin,← ofReal_exp,← ofReal_mul]
  congr 1
  rw [show (Real.pi*A*b*q) = q*y by unfold y; ring]
  ring

theorem logRatio_realMomentDensity {A B b q : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hq : 0 < q) (d e : ℕ) (u : ℝ) :
    logRatioPullback (realMomentDensity A B d e b) (q,u) =
      ((2*reflectionConstant A B b:ℝ):ℂ)*((realExteriorDensity A B b (2*d+e) q u).im:ℂ) := by
  let X := q*Real.exp u
  let Y := q*Real.exp (-u)
  let z : ℂ := (b*q:ℝ)
  have Xp : 0 < X := mul_pos hq (Real.exp_pos u)
  have Yp : 0 < Y := mul_pos hq (Real.exp_pos (-u))
  have XY : X*Y = q^2 := calc
    _ = q^2*(Real.exp u*Real.exp (-u)) := by unfold X Y; ring
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have Q : geometricMean (X,Y) = q := by
    change Real.sqrt X*Real.sqrt Y = q
    rw [← Real.sqrt_mul Xp.le,XY,Real.sqrt_sq_eq_abs,abs_of_pos hq]
  have W : nodeWeight d X*nodeWeight d Y = (q:ℂ)^(2*d)*Complex.exp (-((X+Y:ℝ):ℂ)) := by
    unfold nodeWeight
    rw [mul_mul_mul_comm,← mul_pow,← ofReal_mul,XY,ofReal_pow,pow_mul,← Complex.exp_add,ofReal_add,neg_add]
  have K := weighted_doubleKernel_real_reflection hA hB hb hq u
  change (2*q:ℝ) • realMomentDensity A B d e b (X,Y) = _
  rw [Complex.real_smul,realMomentDensity,Q,W]
  change _*(((q:ℂ)^(2*d)*Complex.exp (-((X+Y:ℝ):ℂ)))*(q:ℂ)^e*doubleKernel A B X Y z) = _
  calc
    _ = ((2*q:ℝ):ℂ)*(q:ℂ)^(2*d+e)*(Complex.exp (-((X+Y:ℝ):ℂ))*doubleKernel A B X Y z) := by
      rw [pow_add]
      ring
    _ = _ := by
      rw [show Complex.exp (-((X+Y:ℝ):ℂ))*doubleKernel A B X Y z = _ from K,
        realExteriorDensity_im hA hB hb hq]
      unfold reflectionConstant
      push_cast
      field_simp [ofReal_ne_zero.mpr hq.ne',ofReal_ne_zero.mpr hb.ne',
        ofReal_ne_zero.mpr Real.pi_ne_zero,ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hA hB)).ne'] <;> ring

noncomputable def realExteriorMoment (A B b : ℝ) (N : ℕ) : ℂ :=
  ∫ p : ℝ×ℝ, realExteriorDensity A B b N p.1 p.2 ∂positiveVolume.prod volume

theorem realMoment_eq_exterior_projection {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hQ : kernelRate A B (2*b) < 1) (d e : ℕ)
    (iZ : Integrable (fun p : ℝ×ℝ => realExteriorDensity A B b (2*d+e) p.1 p.2)
      (positiveVolume.prod volume)) :
    realMoment A B d e b = (((2*reflectionConstant A B b)*(realExteriorMoment A B b (2*d+e)).im:ℝ):ℂ) := by
  let Z (p : ℝ×ℝ) := realExteriorDensity A B b (2*d+e) p.1 p.2
  let F := realMomentDensity A B d e b
  let μ := positiveVolume.prod (volume : Measure ℝ)
  let T := Complex.ofRealCLM.comp Complex.imCLM
  have H := gamma_logRatio_integral (realMomentDensity_measurable A B d e b)
    (realMomentDensity_integrable hA hB hb hQ d e)
  unfold realMoment realExteriorMoment
  rw [ofReal_mul]
  change (∫ p, F p ∂positiveVolume.prod positiveVolume) =
    ((2*reflectionConstant A B b:ℝ):ℂ)*T (∫ p, Z p ∂μ)
  rw [H.2,← integral_prod_symm _ H.1,← T.integral_comp_comm iZ,← integral_const_mul]
  apply integral_congr_ae
  have pq : ∀ᵐ q ∂positiveVolume, 0 < q := ae_restrict_mem measurableSet_Ioi
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := positiveVolume) (ν := volume)).ae pq] with p hp
  exact logRatio_realMomentDensity hA hB hb hp d e p.2

theorem pencil_eq_real_exterior_moments {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hx : b^2 < a/(a-1)^2) (d : ℕ) {e : ℕ} (he : e ≤ 1) (hN : 0 < 2*d+e)
    (hQ : kernelRate (a-1) (1-a⁻¹) (2*b) < 1) :
    let c := a/(a-1)^2
    let x := -(c/b^2)
    let y := -(b^2/c)
    (pencil (2*d+e) c).eval x/(y^2*(x-1)^(2*(2*d+e)+1)) =
      (b^(2*d+e)/2)*((realMoment (a-1) (1-a⁻¹) d e b)+
        (-1:ℂ)^e*realMoment (1-a⁻¹) (a-1) d e b).re := by
  let c := a/(a-1)^2
  let y := -(b^2/c)
  let x := -(c/b^2)
  have cp : 0 < c := (pow_pos hb 2).trans hx
  have p : 0 < b^2/c := div_pos (pow_pos hb _) cp
  have hy : y ≠ 0 := neg_ne_zero.mpr p.ne'
  have hy₁ : |y| < 1 := by
    rw [show y = -(b^2/c) by rfl,abs_neg,abs_of_pos p]
    exact (div_lt_one cp).mpr hx
  have X : y⁻¹ = x := by unfold y x; rw [inv_neg,inv_div]
  have Z : (b:ℂ)^2 = ((-c*y:ℝ):ℂ) := by
    rw [← ofReal_pow]
    congr 1
    unfold y
    field_simp [cp.ne'] <;> ring
  have h := pencil_eq_exterior_integral ha d he hN hy hy₁ Z
    (by rw [norm_real,Real.norm_of_nonneg hb.le]; exact hQ)
  rw [X,exteriorIntegral_real ha hb hQ d e] at h
  have E := congrArg Complex.re h
  simp only [← ofReal_pow,← ofReal_ofNat,← ofReal_div,← ofReal_mul,ofReal_re,mul_re,ofReal_im,zero_mul,
    sub_zero] at E
  change _ = (b^(2*d+e)/2)*(realMoment (a-1) (1-a⁻¹) d e b+
    (-1:ℂ)^e*realMoment (1-a⁻¹) (a-1) d e b).re
  exact E.trans (by rw [pow_add]; ring)

end GLZ.ExteriorGamma
