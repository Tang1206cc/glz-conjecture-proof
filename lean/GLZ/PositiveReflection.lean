module

public import GLZ.ExteriorIntegral
public import GLZ.BinetScale

/-! Reflection of the imaginary double Gamma kernel. The two exponential
terms retain their exact difference and share the same Stirling weight. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex GLZ.Binet GLZ.ExteriorGamma

noncomputable def reflectionNu (A B b : ℝ) : ℝ := b*(A+B)/2

noncomputable def reflectionClock (A B b : ℝ) : ℝ :=
  b*((A-B)*(1-Real.log b)-A*Real.log A+B*Real.log B)

noncomputable def reflectionShift (A b : ℝ) : ℝ := 2*Real.pi*A*b

noncomputable def reflectionPhase (A B b u : ℝ) : ℂ :=
  (2*Real.cosh u-Real.pi*reflectionNu A B b:ℝ)+
    ((reflectionClock A B b+2*reflectionNu A B b*u:ℝ):ℂ)*I

private theorem sqrt_identity {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    A*Real.sqrt (B/A) = Real.sqrt (A*B) := by
  rw [Real.sqrt_div hB.le,Real.sqrt_mul hA.le,← mul_div_assoc]
  have p : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  apply (div_eq_iff p.ne').mpr
  calc
    _ = (Real.sqrt A)^2*Real.sqrt B := by rw [Real.sq_sqrt hA.le]
    _ = _ := by ring

private theorem gammaRatio_reflection {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {z : ℂ} (hz : z ≠ 0) :
    Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z) =
      scaleStirling A B z*Complex.exp (scaleExponent A B z)/((Real.sqrt (A*B):ℂ)*z) := by
  have Az : (A:ℂ)*z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hA.ne') hz
  have sz : ((Real.sqrt (A*B):ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hA hB)).ne'
  have S : (A:ℂ)*(Real.sqrt (B/A):ℂ) = (Real.sqrt (A*B):ℂ) := by
    rw [← ofReal_mul,sqrt_identity hA hB]
  have h : Complex.exp (-scaleExponent A B z)*Complex.exp (scaleExponent A B z) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  unfold scaleStirling
  rw [show 1+(A:ℂ)*z=(A:ℂ)*z+1 by ring,Gamma_add_one _ Az]
  have E : (Real.sqrt (B/A):ℂ)*(((A:ℂ)*z)*Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z))*
      Complex.exp (-scaleExponent A B z)*Complex.exp (scaleExponent A B z) =
    ((Real.sqrt (A*B):ℂ)*z)*(Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z)) := by
    rw [← S]
    calc
      _ = (A:ℂ)*(Real.sqrt (B/A):ℂ)*z*(Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z))*
        (Complex.exp (-scaleExponent A B z)*Complex.exp (scaleExponent A B z)) := by
          simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [h,mul_one]
  rw [E,mul_div_cancel_left₀ _ (mul_ne_zero sz hz)]

private theorem gamma_reflection_inv {z : ℂ} (h₁ : Gamma z ≠ 0) (h₂ : Gamma (1-z) ≠ 0) :
    (Gamma (1-z))⁻¹ = Gamma z*Complex.sin ((Real.pi:ℂ)*z)/(Real.pi:ℂ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub z
  have hs : Complex.sin ((Real.pi:ℂ)*z) ≠ 0 := by
    intro e
    rw [e,div_zero] at h
    exact mul_ne_zero h₁ h₂ h
  have P := (eq_div_iff hs).mp h
  apply (eq_div_iff (ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  calc
    _ = (Gamma (1-z))⁻¹*(Gamma z*Gamma (1-z)*Complex.sin ((Real.pi:ℂ)*z)) := by rw [P]
    _ = (Gamma z*Complex.sin ((Real.pi:ℂ)*z))*((Gamma (1-z))⁻¹*Gamma (1-z)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h₂,mul_one]

private theorem phase_exponent {A B b q : ℝ} (hb : 0 < b) (hq : 0 < q) (u : ℝ) :
    let z := ((b*q:ℝ):ℂ)*I
    let X := q*Real.exp u
    let Y := q*Real.exp (-u)
    scaleExponent A B z+(-(Real.log X:ℂ))*((A:ℂ)*z)
      +(-(Real.log Y:ℂ))*(-((B:ℂ)*z))-(X+Y:ℝ) =
      -(q:ℂ)*reflectionPhase A B b u-((Real.pi*A*b*q:ℝ):ℂ) := by
  let v := b*q
  have vp : 0 < v := mul_pos hb hq
  have X : Real.log (q*Real.exp u) = Real.log q+u := by
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp]
  have Y : Real.log (q*Real.exp (-u)) = Real.log q-u := by
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
  have L : Complex.log ((v:ℂ)*I) = (Real.log v:ℂ)+((Real.pi/2:ℝ):ℂ)*I := by
    rw [Complex.log_ofReal_mul vp I_ne_zero,Complex.log_I,ofReal_div,ofReal_ofNat]
  dsimp only
  rw [X,Y,scaleExponent,L,Real.log_mul hb.ne' hq.ne']
  unfold reflectionPhase reflectionClock reflectionNu
  rw [Real.cosh_eq]
  apply Complex.ext <;> simp only [add_re,sub_re,mul_re,neg_re,I_re,I_im,mul_im,add_im,sub_im,
    neg_im,ofReal_re,ofReal_im,one_re,one_im] <;> norm_num <;> ring

/-- Pointwise weighted reflection identity in the geometric mean and
log-ratio coordinates. -/
theorem weighted_doubleKernel_reflection {A B b q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hq : 0 < q) (u : ℝ) :
    let z := ((b*q:ℝ):ℂ)*I
    let X := q*Real.exp u
    let Y := q*Real.exp (-u)
    Complex.exp (-((X+Y:ℝ):ℂ))*doubleKernel A B X Y z =
      scaleStirling A B z *
        (Complex.exp (-(q:ℂ)*reflectionPhase A B b u)-
          Complex.exp (-(q:ℂ)*(reflectionPhase A B b u+(reflectionShift A b:ℂ)))) /
        ((2*Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ) := by
  let v := b*q
  let z := (v:ℂ)*I
  let X := q*Real.exp u
  let Y := q*Real.exp (-u)
  let C := reflectionPhase A B b u
  let S := (Real.pi*A*b*q:ℝ)
  have vp : 0 < v := mul_pos hb hq
  have zn : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr vp.ne') I_ne_zero
  have g₀ : Gamma ((A:ℂ)*z) ≠ 0 := by
    apply Gamma_ne_zero
    intro n h
    have H := congrArg Complex.im h
    simp only [z,mul_im,ofReal_re,ofReal_im,I_re,I_im,neg_im,natCast_im,zero_mul,
      mul_one,add_zero,neg_zero] at H
    exact (mul_pos hA vp).ne' H
  have g₁ : Gamma (1-(A:ℂ)*z) ≠ 0 := by
    apply Gamma_ne_zero_of_re_pos
    simp [z,mul_re,mul_im]
  have sn : Complex.sin ((Real.pi:ℂ)*((A:ℂ)*z)) =
      (Complex.exp (S:ℂ)-Complex.exp (-(S:ℂ)))*I/2 := by
    rw [show (Real.pi:ℂ)*((A:ℂ)*z) = (S:ℂ)*I by dsimp [z,v,S]; push_cast; ring,
      Complex.sin_mul_I,Complex.sinh]
    ring
  let E := scaleExponent A B z
  let L := -(Real.log X:ℂ)*((A:ℂ)*z)
  let R := -(Real.log Y:ℂ)*(-((B:ℂ)*z))
  let U := -((X+Y:ℝ):ℂ)
  have w : E+L+R+U = -(q:ℂ)*C-(S:ℂ) := phase_exponent hb hq u
  have a₁ : E+L+R+U+(S:ℂ) = -(q:ℂ)*C := by rw [w]; ring
  have a₂ : E+L+R+U-(S:ℂ) = -(q:ℂ)*(C+(reflectionShift A b:ℂ)) := by
    rw [w]
    unfold S reflectionShift
    push_cast
    ring
  change Complex.exp U*doubleKernel A B X Y z = _
  rw [doubleKernel,gammaFactor,gammaFactor,gamma_reflection_inv g₀ g₁,sn,sub_neg_eq_add]
  change Complex.exp U*((Complex.exp L*(Gamma ((A:ℂ)*z)*
    ((Complex.exp (S:ℂ)-Complex.exp (-(S:ℂ)))*I/2)/(Real.pi:ℂ)))*
    (Complex.exp R*(Gamma (1+(B:ℂ)*z))⁻¹)) = _
  calc
    _ = (Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z))*
      (Complex.exp L*Complex.exp R*Complex.exp U*
      (Complex.exp (S:ℂ)-Complex.exp (-(S:ℂ))))*I/((2*Real.pi:ℝ):ℂ) := by
        push_cast
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
    _ = _ := by
      rw [gammaRatio_reflection hA hB zn]
      have h₀ : Complex.exp E*(Complex.exp L*Complex.exp R*Complex.exp U*
          (Complex.exp (S:ℂ)-Complex.exp (-(S:ℂ)))) =
        Complex.exp (-(q:ℂ)*C)-Complex.exp (-(q:ℂ)*(C+(reflectionShift A b:ℂ))) := by
        rw [← a₁,← a₂]
        simp only [Complex.exp_add,Complex.exp_sub,Complex.exp_neg]
        ring
      rw [← h₀]
      have M : ((Real.sqrt (A*B):ℂ)*z)*((2*Real.pi:ℝ):ℂ) =
          ((2*Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ)*I := by
        dsimp only [z,v]
        push_cast
        ring
      have eq : ((Real.sqrt (A*B):ℂ)*z)⁻¹*I*(((2*Real.pi:ℝ):ℂ))⁻¹ =
          (((2*Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ))⁻¹ := calc
        _ = (((Real.sqrt (A*B):ℂ)*z)*((2*Real.pi:ℝ):ℂ))⁻¹*I := by
          rw [mul_inv_rev]
          ring
        _ = _ := by
          rw [M,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ I_ne_zero,one_mul]
      simp only [div_eq_mul_inv]
      change _ = scaleStirling A B z*(Complex.exp E*(Complex.exp L*Complex.exp R*Complex.exp U*
        (Complex.exp (S:ℂ)-Complex.exp (-(S:ℂ)))))*(((2*Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ))⁻¹
      rw [← eq]
      dsimp only [E]
      ring

end GLZ.PositivePhase
