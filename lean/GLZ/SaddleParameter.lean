module

public import GLZ.SaddleActionBounds
public import GLZ.PositiveKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The complex contour parameter and its exact quadratic expansion
at the saddle. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex

noncomputable def saddleParameter (W ν : ℝ) (z : ℂ) : ℂ :=
  I*((W:ℂ)-schlafliAction ν z)

theorem saddleParameter_deriv (W ν : ℝ) (z : ℂ) :
    HasDerivAt (saddleParameter W ν) (2*I*((ν:ℂ)-Complex.cosh z)) z := by
  have a := (Complex.hasDerivAt_sinh z).sub ((hasDerivAt_id z).const_mul (ν:ℂ))
  have e := ((a.const_mul (2:ℂ)).const_sub (W:ℂ)).const_mul I
  convert e using 1
  · funext x
    unfold saddleParameter schlafliAction
    simp only [Pi.sub_apply,id_eq]
  · ring

theorem saddleParameter_at_saddle (W β : ℝ) :
    saddleParameter W (Real.cos β) ((β:ℂ)*I) = saddleValue W β := by
  unfold saddleParameter schlafliAction saddleValue realPart
  rw [Complex.sinh_mul_I,← Complex.ofReal_sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem saddleParameter_sub_saddle (W β : ℝ) (z : ℂ) :
    saddleParameter W (Real.cos β) ((β:ℂ)*I+z)-saddleValue W β =
      2*(Real.sin β:ℂ)*(Complex.cosh z-1)-
      2*I*(Real.cos β:ℂ)*(Complex.sinh z-z) := by
  rw [← saddleParameter_at_saddle W β]
  unfold saddleParameter schlafliAction
  rw [Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem saddleParameter_parts (W ν v δ : ℝ) :
    let Z := saddleParameter W ν ((v:ℂ)+(δ:ℂ)*I)
    Z.re = 2*(Real.cosh v*Real.sin δ-ν*δ) ∧
    Z.im = W+2*(ν*v-Real.sinh v*Real.cos δ) := by
  unfold saddleParameter schlafliAction
  rw [Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← Complex.ofReal_sin,
    ← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sinh]
  simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,zero_add,add_zero,mul_one,one_mul,zero_sub,
    show (2:ℂ).re = (2:ℝ) by norm_num,show (2:ℂ).im = 0 by norm_num]
  constructor <;> ring

end GLZ.PositivePhase
