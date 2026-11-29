module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The sine Laplace transform used in the Binet kernel expansion. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set MeasureTheory

theorem integral_sine_laplace {z : ℂ} (hz : 0 < z.re) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), (Real.sin (u*t):ℂ)*Complex.exp (-z*(t:ℂ))) =
      (u:ℂ)/(z^2+(u:ℂ)^2) := by
  let P := -z-(u:ℂ)*I
  let Q := -z+(u:ℂ)*I
  have p : P.re < 0 := by simpa [P,mul_re] using neg_neg_of_pos hz
  have q : Q.re < 0 := by simpa [Q,mul_re] using neg_neg_of_pos hz
  have Pn : P ≠ 0 := fun e => p.ne (by rw [e,zero_re])
  have Qn : Q ≠ 0 := fun e => q.ne (by rw [e,zero_re])
  have s (t : ℝ) : (Real.sin (u*t):ℂ)*Complex.exp (-z*(t:ℂ)) =
      (I/2)*(Complex.exp (P*(t:ℂ))-Complex.exp (Q*(t:ℂ))) := by
    rw [ofReal_sin,Complex.sin,ofReal_mul,
      show P*(t:ℂ) = -((u:ℂ)*(t:ℂ))*I + -z*(t:ℂ) by unfold P; ring,
      show Q*(t:ℂ) = ((u:ℂ)*(t:ℂ))*I + -z*(t:ℂ) by unfold Q; ring,
      Complex.exp_add,Complex.exp_add]
    ring
  simp_rw [s]
  rw [integral_const_mul,integral_sub (integrableOn_exp_mul_complex_Ioi p 0) (integrableOn_exp_mul_complex_Ioi q 0),
    integral_exp_mul_complex_Ioi p 0,integral_exp_mul_complex_Ioi q 0]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero]
  have e : P*Q = z^2+(u:ℂ)^2 := by
    unfold P Q
    ring_nf
    simp [I_sq]
  rw [← e]
  field_simp [Pn,Qn]
  unfold P Q
  ring_nf
  simp [I_sq]

end GLZ.Binet
