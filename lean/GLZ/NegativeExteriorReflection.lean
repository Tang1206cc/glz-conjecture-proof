module

public import GLZ.NegativeExteriorClock
public import GLZ.DoubleGammaKernel

/-! On the negative exterior axis the two Gamma kernels have real
arguments. Reflection is valid even at the reciprocal Gamma zeros. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet GLZ.PositivePhase GLZ.ExteriorGamma

theorem inverse_Gamma_reflection_ofReal {x : ℝ} (hx : 0 < x) :
    (Gamma (1-(x:ℂ)))⁻¹ = Gamma (x:ℂ)*Complex.sin ((Real.pi:ℂ)*(x:ℂ))/(Real.pi:ℂ) := by
  let p := Gamma (x:ℂ)
  let q := Gamma (1-(x:ℂ))
  let s := Complex.sin ((Real.pi:ℂ)*(x:ℂ))
  have pn : p ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa only [ofReal_re] using hx)
  have n : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have E : p*q = (Real.pi:ℂ)/s := Complex.Gamma_mul_Gamma_one_sub (x:ℂ)
  by_cases hs : s = 0
  · rw [hs,div_zero] at E
    have q₀ := (mul_eq_zero.mp E).resolve_left pn
    change q⁻¹ = p*s/(Real.pi:ℂ)
    simp only [hs,q₀,inv_zero,mul_zero,zero_div]
  have eq : p*q*s = (Real.pi:ℂ) := (eq_div_iff hs).mp E
  have nq : q ≠ 0 := fun h => n (by simpa only [h,mul_zero,zero_mul] using eq.symm)
  change q⁻¹ = p*s/(Real.pi:ℂ)
  apply (eq_div_iff n).mpr
  calc
    _ = q⁻¹*(p*q*s) := by rw [eq]
    _ = (p*s)*(q⁻¹*q) := by ring
    _ = _ := by rw [inv_mul_cancel₀ nq,mul_one]

private theorem gammaRatio_real_reflection {A B z : ℝ} (hA : 0 < A) (hB : 0 < B) (hz : 0 < z) :
    Gamma ((A:ℂ)*(z:ℂ))/Gamma (1+(B:ℂ)*(z:ℂ)) =
      scaleStirling A B (z:ℂ)*Complex.exp (scaleExponent A B (z:ℂ)) /
        ((Real.sqrt (A*B):ℂ)*(z:ℂ)) := by
  have S : A*Real.sqrt (B/A) = Real.sqrt (A*B) := by
    rw [Real.sqrt_div hB.le,Real.sqrt_mul hA.le,← mul_div_assoc]
    apply (div_eq_iff (Real.sqrt_pos.mpr hA).ne').mpr
    rw [mul_comm (Real.sqrt A),mul_assoc,← pow_two,Real.sq_sqrt hA.le,mul_comm]
  have S' : (A:ℂ)*(Real.sqrt (B/A):ℂ) = (Real.sqrt (A*B):ℂ) := by rw [← ofReal_mul,S]
  have p : ((A:ℂ)*(z:ℂ)) ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hA.ne') (ofReal_ne_zero.mpr hz.ne')
  have Q := Gamma_add_one ((A:ℂ)*(z:ℂ)) p
  have K : (Real.sqrt (A*B):ℂ)*(z:ℂ) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hA hB)).ne') (ofReal_ne_zero.mpr hz.ne')
  unfold scaleStirling
  rw [show 1+(A:ℂ)*(z:ℂ) = (A:ℂ)*(z:ℂ)+1 by ring,Q]
  apply (eq_div_iff K).mpr
  rw [← S']
  have e : Complex.exp (-scaleExponent A B (z:ℂ))*Complex.exp (scaleExponent A B (z:ℂ)) = 1 := by
    rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  have E : (Real.sqrt (B/A):ℂ)*(((A:ℂ)*(z:ℂ))*Gamma ((A:ℂ)*(z:ℂ))/Gamma (1+(B:ℂ)*(z:ℂ)))*
      Complex.exp (-scaleExponent A B (z:ℂ))*Complex.exp (scaleExponent A B (z:ℂ)) =
      (Gamma ((A:ℂ)*(z:ℂ))/Gamma (1+(B:ℂ)*(z:ℂ)))*((A:ℂ)*(Real.sqrt (B/A):ℂ)*(z:ℂ))*
        (Complex.exp (-scaleExponent A B (z:ℂ))*Complex.exp (scaleExponent A B (z:ℂ))) := by
    simp only [div_eq_mul_inv]
    ring
  rw [E,e,mul_one]

noncomputable def realReflectionPhase (A B b u : ℝ) : ℝ :=
  2*Real.cosh u+reflectionClock A B b+2*reflectionNu A B b*u

private theorem realReflection_exponent {A B b q : ℝ} (hb : 0 < b) (hq : 0 < q) (u : ℝ) :
    let X := q*Real.exp u
    let Y := q*Real.exp (-u)
    let z := ((b*q:ℝ):ℂ)
    scaleExponent A B z+(-(Real.log X:ℂ))*((A:ℂ)*z)+
      (-(Real.log Y:ℂ))*(-((B:ℂ)*z))-(X+Y:ℝ) =
      ((-q*realReflectionPhase A B b u:ℝ):ℂ) := by
  have X : Real.log (q*Real.exp u) = Real.log q+u := by
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp]
  have Y : Real.log (q*Real.exp (-u)) = Real.log q-u := by
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
  dsimp only
  rw [X,Y,scaleExponent,← ofReal_log (mul_pos hb hq).le,Real.log_mul hb.ne' hq.ne']
  unfold realReflectionPhase reflectionClock reflectionNu
  rw [Real.cosh_eq]
  push_cast
  ring

theorem weighted_doubleKernel_real_reflection {A B b q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hq : 0 < q) (u : ℝ) :
    let X := q*Real.exp u
    let Y := q*Real.exp (-u)
    let z := ((b*q:ℝ):ℂ)
    Complex.exp (-((X+Y:ℝ):ℂ))*doubleKernel A B X Y z =
      scaleStirling A B z*Complex.exp ((-q*realReflectionPhase A B b u:ℝ):ℂ)*
        Complex.sin ((Real.pi*A*b*q:ℝ):ℂ)/((Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ) := by
  let X := q*Real.exp u
  let Y := q*Real.exp (-u)
  let z := ((b*q:ℝ):ℂ)
  let x := -(Real.log X:ℂ)*((A:ℂ)*z)
  let y := -(Real.log Y:ℂ)*(-((B:ℂ)*z))
  let r := -((X+Y:ℝ):ℂ)
  let p := Complex.sin ((Real.pi*A*b*q:ℝ):ℂ)
  let D := (Real.sqrt (A*B):ℂ)*z
  have x₀ : (Gamma (1-(A:ℂ)*z))⁻¹ =
      Gamma ((A:ℂ)*z)*p/(Real.pi:ℂ) := by
    have g := inverse_Gamma_reflection_ofReal (mul_pos hA (mul_pos hb hq))
    push_cast at g
    simpa only [z,p,ofReal_mul,mul_assoc] using g
  have E : Complex.exp r*doubleKernel A B X Y z =
      Complex.exp (x+y+r)*(Gamma ((A:ℂ)*z)/Gamma (1+(B:ℂ)*z))*p/(Real.pi:ℂ) := by
    unfold doubleKernel gammaFactor
    rw [x₀,sub_neg_eq_add,Complex.exp_add,Complex.exp_add]
    simp only [x,y,r,div_eq_mul_inv]
    ring
  change Complex.exp r*doubleKernel A B X Y z = _
  rw [E,gammaRatio_real_reflection hA hB (mul_pos hb hq)]
  have ph : scaleExponent A B z+x+y+r = ((-q*realReflectionPhase A B b u:ℝ):ℂ) := by
    simpa only [x,y,z,r,sub_eq_add_neg] using realReflection_exponent (A := A) (B := B) hb hq u
  have d : ((Real.pi*Real.sqrt (A*B)*b*q:ℝ):ℂ) = (Real.pi:ℂ)*D := by
    unfold D z
    push_cast
    ring
  change _ = scaleStirling A B z*Complex.exp ((-q*realReflectionPhase A B b u:ℝ):ℂ)*p/_
  rw [d,← ph,show scaleExponent A B z+x+y+r = scaleExponent A B z+(x+y+r) by ring,
    Complex.exp_add (scaleExponent A B z) (x+y+r)]
  simp only [div_eq_mul_inv,D,mul_inv_rev]
  ring

end GLZ.WaveNodes
