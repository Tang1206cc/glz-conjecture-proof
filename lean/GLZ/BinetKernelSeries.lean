module

public import GLZ.BinetKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! The partial fractions of the Binet kernel follow from the cotangent
series on the imaginary axis. -/

@[expose] public section

namespace GLZ.Binet

open Complex

noncomputable def binetSeriesRate (n : ℕ) : ℝ := 2*Real.pi*((n:ℝ)+1)

theorem binetSeriesRate_pos (n : ℕ) : 0 < binetSeriesRate n := by
  unfold binetSeriesRate
  positivity

theorem binet_kernel_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((2*t/(t^2+binetSeriesRate n^2):ℝ):ℂ)) (kernel t:ℂ) := by
  let u := t/(2*Real.pi)
  let x := (u:ℂ)*I
  let C := -(2*Real.pi:ℝ)
  let D : ℂ := (C:ℂ)*I
  have up : 0 < u := by unfold u; positivity
  have xi : x.im = u := by unfold x; simp [mul_im]
  have xU : 0 < x.im := xi.symm ▸ up
  have X : x ∈ integerComplement := UpperHalfPlane.coe_mem_integerComplement ⟨x,xU⟩
  have Dn : D ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))) I_ne_zero
  have H : (Real.pi:ℂ)*x = ((t/2:ℝ):ℂ)*I := by
    unfold x u
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  have Ii : I⁻¹ = -I := by
    apply inv_eq_of_mul_eq_one_left
    rw [neg_mul,← pow_two,I_sq,neg_neg]
  have G : D*(kernel t:ℂ) = (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x)-1/x := by
    rw [H,Complex.cot,Complex.cos_mul_I,Complex.sin_mul_I,← ofReal_cosh,← ofReal_sinh]
    unfold x
    simp only [div_eq_mul_inv,mul_inv,Ii,one_mul]
    unfold D C kernel auxKernel u
    push_cast
    field_simp [ofReal_ne_zero.mpr ht.ne',ofReal_ne_zero.mpr Real.pi_ne_zero,
      ofReal_ne_zero.mpr ((Real.sinh_pos_iff.mpr (half_pos ht)).ne')] <;> ring
  have J (n : ℕ) :
      D*((2*t/(t^2+binetSeriesRate n^2):ℝ):ℂ) = cotTerm x n := by
    let p : ℂ := (n:ℂ)+1
    have Q₀ : x-p ≠ 0 := by
      intro e
      have v := congrArg Complex.im e
      change (x-p).im = 0 at v
      simp [sub_im,xi,p] at v
      exact up.ne' v
    have Q₁ : x+p ≠ 0 := by
      intro e
      have v := congrArg Complex.im e
      change (x+p).im = 0 at v
      simp [add_im,xi,p] at v
      exact up.ne' v
    have d : t^2+binetSeriesRate n^2 ≠ 0 := by positivity
    have dq : (t:ℂ)^2+(binetSeriesRate n:ℂ)^2 ≠ 0 := by
      rw [← ofReal_pow,← ofReal_pow,← ofReal_add]
      exact ofReal_ne_zero.mpr d
    change D*((2*t/(t^2+binetSeriesRate n^2):ℝ):ℂ) = 1/(x-p)+1/(x+p)
    push_cast
    field_simp [dq,Q₀,Q₁]
    unfold x u D C p binetSeriesRate
    push_cast
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring_nf
    have I₃ : I^3 = -I := by rw [pow_succ,I_sq,neg_one_mul]
    all_goals try simp only [I_sq,I₃,one_mul,neg_mul,mul_neg]
    all_goals ring
  have a := (summable_cotTerm X).hasSum
  have v : HasSum (fun n : ℕ => D*((2*t/(t^2+binetSeriesRate n^2):ℝ):ℂ)) (D*(kernel t:ℂ)) := by
    simp_rw [J]
    rw [G,cot_series_rep' X]
    exact a
  simpa only [← mul_assoc,inv_mul_cancel₀ Dn,one_mul] using v.mul_left D⁻¹

end GLZ.Binet
