module

public import GLZ.AiryContourDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Basic

/-! The fifth-order remainder of the hyperbolic action and the
exponential comparison on a common decaying contour. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Finset

theorem norm_exp_sub_exp_le {z w : ℂ} {M : ℝ} (hz : z.re ≤ M) (hw : w.re ≤ M) :
    ‖Complex.exp z-Complex.exp w‖ ≤ Real.exp M*‖z-w‖ := by
  let f (t : ℝ) := Complex.exp (w+(z-w)*(t:ℂ))
  let D (t : ℝ) := f t*(z-w)
  have d (t : ℝ) : HasDerivAt f (D t) t := by
    have c : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa only [D,f,mul_one] using ((c.const_mul (z-w)).const_add w).cexp
  have h (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖D t‖ ≤ Real.exp M*‖z-w‖ := by
    unfold D f
    rw [norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    simp only [add_re,mul_re,sub_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht.2.le),
      mul_nonneg (sub_nonneg.mpr hz) ht.1]
  have B := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (d t).hasDerivWithinAt) h
  simpa only [f,ofReal_zero,ofReal_one,mul_zero,add_zero,mul_one,add_sub_cancel] using B

theorem sinh_cubic_remainder (z : ℂ) :
    ‖2*Complex.sinh z-2*z-z^3/3‖ ≤ ‖z‖^5*Real.cosh ‖z‖/60 := by
  let p := ‖z‖
  let U (n : ℕ) := z^(2*n+1)/((2*n+1).factorial:ℂ)
  let V (n : ℕ) := (p^5/120)*(p^(2*n)/((2*n).factorial:ℝ))
  have SU : Summable U := z.hasSum_sinh.summable
  have SU₂ : Summable (fun n => U (n+2)) := (summable_nat_add_iff 2).mpr SU
  have SV := (Real.hasSum_cosh p).mul_left (p^5/120)
  have H (n : ℕ) : ‖U (n+2)‖ ≤ V n := by
    have E : 2*(n+2)+1 = 2*n+5 := by omega
    have L := Nat.le_of_dvd (Nat.factorial_pos (2*n+5))
      (Nat.factorial_mul_factorial_dvd_factorial_add (2*n) 5)
    rw [show (5:ℕ).factorial = 120 by decide] at L
    have L' : (120:ℝ)*((2*n).factorial:ℝ) ≤ ((2*n+5).factorial:ℝ) := by
      rw [mul_comm]
      exact_mod_cast L
    have D : (0:ℝ) < ((2*n).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*n)
    simp only [U,V,E,norm_div,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ p^(2*n+5)/(120*((2*n).factorial:ℝ)) :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (by positivity) L'
      _ = _ := by rw [pow_add]; field_simp [D.ne']
  have SNorm : Summable (fun n => ‖U (n+2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) H SV.summable
  have Q : (∑ i ∈ range 2, U i) = z+z^3/6 := by
    norm_num [sum_range_succ,U,Nat.factorial]
  have E : 2*Complex.sinh z-2*z-z^3/3 = 2*(∑' n, U (n+2)) := by
    have h : (∑' n, U n) = Complex.sinh z := z.hasSum_sinh.tsum_eq
    rw [← h,← SU.sum_add_tsum_nat_add 2,Q]
    ring
  rw [E,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  have W := (norm_tsum_le_tsum_norm SNorm).trans (SNorm.tsum_le_tsum H SV.summable)
  have W' : ‖∑' n, U (n+2)‖ ≤ (p^5/120)*Real.cosh p := W.trans_eq SV.tsum_eq
  change 2*‖∑' n, U (n+2)‖ ≤ p^5*Real.cosh p/60
  linarith only [W']

end GLZ.PositivePhase
