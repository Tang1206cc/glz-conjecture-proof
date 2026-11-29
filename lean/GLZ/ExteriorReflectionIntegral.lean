module

public import GLZ.ImaginaryMoment
public import GLZ.GammaCoordinates
public import GLZ.PositiveReflection

/-! The positive-axis pencil is a real projection of the two exact
reflection terms in the exterior convergence domain. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex GLZ.Binet GLZ.ExteriorGamma MeasureTheory Set

noncomputable def reflectionDensity (A B b : ℝ) (N : ℕ) (q u : ℝ) : ℂ :=
  (q:ℂ)^N*scaleStirling A B (((b*q:ℝ):ℂ)*I)*
    (Complex.exp (-(q:ℂ)*reflectionPhase A B b u)-
      Complex.exp (-(q:ℂ)*(reflectionPhase A B b u+(reflectionShift A b:ℂ))))

noncomputable def reflectedMoment (A B b : ℝ) (N : ℕ) : ℂ :=
  ∫ u : ℝ, ∫ q, reflectionDensity A B b N q u ∂positiveVolume

noncomputable def reflectionConstant (A B b : ℝ) : ℝ :=
  (Real.pi*Real.sqrt (A*B)*b)⁻¹

theorem reflectionConstant_pos {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) :
    0 < reflectionConstant A B b :=
  inv_pos.mpr (mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hA hB))) hb)

private theorem reflection_pullback {A B b q : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hq : 0 < q) (d e : ℕ) (u : ℝ) :
    logRatioPullback (imaginaryMomentDensity A B d e b) (q,u) =
      (reflectionConstant A B b:ℂ)*reflectionDensity A B b (2*d+e) q u := by
  let X := q*Real.exp u
  let Y := q*Real.exp (-u)
  let z := (((b*q:ℝ):ℂ)*I)
  have Xp : 0 < X := mul_pos hq (Real.exp_pos u)
  have Yp : 0 < Y := mul_pos hq (Real.exp_pos (-u))
  have XY : X*Y = q^2 := calc
    _ = q^2*(Real.exp u*Real.exp (-u)) := by dsimp [X,Y]; ring
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have Q : geometricMean (X,Y) = q := by
    change Real.sqrt X*Real.sqrt Y = q
    rw [← Real.sqrt_mul Xp.le,XY,Real.sqrt_sq_eq_abs,abs_of_pos hq]
  have W : nodeWeight d X*nodeWeight d Y =
      (q:ℂ)^(2*d)*Complex.exp (-((X+Y:ℝ):ℂ)) := by
    unfold nodeWeight
    rw [mul_mul_mul_comm,← mul_pow,← ofReal_mul,XY,ofReal_pow,pow_mul,
      ← Complex.exp_add,ofReal_add,neg_add]
  have K := weighted_doubleKernel_reflection hA hB hb hq u
  dsimp only at K
  change (2*q:ℝ) • imaginaryMomentDensity A B d e b (X,Y) = _
  rw [Complex.real_smul,imaginaryMomentDensity,Q,W]
  change _*(((q:ℂ)^(2*d)*Complex.exp (-((X+Y:ℝ):ℂ)))*(q:ℂ)^e*doubleKernel A B X Y z) = _
  calc
    _ = ((2*q:ℝ):ℂ)*(q:ℂ)^(2*d+e)*
        (Complex.exp (-((X+Y:ℝ):ℂ))*doubleKernel A B X Y z) := by rw [pow_add]; ring
    _ = _ := by
      change _* (_*doubleKernel A B (q*Real.exp u) (q*Real.exp (-u)) (((b*q:ℝ):ℂ)*I)) = _
      rw [K]
      unfold reflectionDensity reflectionConstant
      have P : (Real.pi:ℝ)*Real.sqrt (A*B)*b ≠ 0 :=
        (mul_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hA hB))) hb).ne'
      have p : (Real.pi:ℂ)*((Real.sqrt (A*B):ℝ):ℂ)*(b:ℂ) ≠ 0 := by
        simp only [← ofReal_mul]
        exact ofReal_ne_zero.mpr P
      push_cast
      field_simp [p,ofReal_ne_zero.mpr hq.ne',ofReal_ne_zero.mpr hb.ne',
        ofReal_ne_zero.mpr Real.pi_ne_zero,
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hA hB)).ne']

theorem imaginaryMoment_eq_reflected {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hQ : kernelRate A B (2*b) < 1) (d e : ℕ) :
    imaginaryMoment A B d e b = (reflectionConstant A B b:ℂ)*reflectedMoment A B b (2*d+e) := by
  have H := gamma_logRatio_integral (imaginaryMomentDensity_measurable A B d e b)
    (imaginaryMomentDensity_integrable hA hB hb hQ d e)
  rw [imaginaryMoment,H.2,reflectedMoment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with q hq
  exact reflection_pullback hA hB hb hq d e u

theorem pencil_eq_reflection_projection {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hx : b^2 < a/(a-1)^2) (d : ℕ) {e : ℕ} (he : e ≤ 1) (hN : 0 < 2*d+e)
    (hQ : kernelRate (a-1) (1-a⁻¹) (2*b) < 1) :
    let c := a/(a-1)^2
    let x := c/b^2
    let y := b^2/c
    (pencil (2*d+e) c).eval x/(y^2*(x-1)^(2*(2*d+e)+1)) =
      ((-1:ℝ)^d*b^(2*d+e)*reflectionConstant (a-1) (1-a⁻¹) b)*
        (I^e*reflectedMoment (a-1) (1-a⁻¹) b (2*d+e)).re := by
  let c := a/(a-1)^2
  let x := c/b^2
  let y := b^2/c
  let A := a-1
  let B := 1-a⁻¹
  let ζ := (b:ℂ)*I
  have cp : 0 < c := (pow_pos hb 2).trans hx
  have bp : 0 < y := div_pos (pow_pos hb _) cp
  have b1 : |y| < 1 := by rw [abs_of_pos bp]; exact (div_lt_one cp).mpr hx
  have E : ζ^2 = ((-c*y:ℝ):ℂ) := by
    rw [mul_pow,I_sq,show -c*y = -(b^2) by unfold y; field_simp]
    simp only [ofReal_neg,ofReal_pow,mul_neg,mul_one]
  have bs : ‖ζ‖ = b := by
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have x0 : y⁻¹ = x := inv_div _ _
  have Ap : 0 < A := by dsimp [A]; linarith
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have H := pencil_eq_exterior_integral ha d he hN bp.ne' b1 E (by rw [bs]; exact hQ)
  rw [x0,exteriorIntegral_imaginary ha hb hQ d e,imaginaryMoment_eq_reflected Ap Bp hb hQ d e] at H
  have Z : ζ^(2*d) = ((b^(2*d)*(-1:ℝ)^d:ℝ):ℂ) := by
    rw [mul_pow,pow_mul I 2 d,I_sq]
    simp only [ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one]
  have G (r : ℝ) (w : ℂ) : ((r:ℂ)*w).re = r*w.re := by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have F (r : ℝ) (z w : ℂ) : (z*((r:ℂ)*w)).re = r*(z*w).re := by
    rw [show z*((r:ℂ)*w) = (r:ℂ)*(z*w) by ring,G]
  rw [Z,← ofReal_pow,F] at H
  have R := congrArg Complex.re H
  simp only [G,ofReal_re] at R
  dsimp only
  change _ = ((-1:ℝ)^d*b^(2*d+e)*reflectionConstant A B b)*
    (I^e*reflectedMoment A B b (2*d+e)).re
  rw [R,pow_add]
  ring

end GLZ.PositivePhase
