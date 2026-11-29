module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The periodic Barnes multiplier has a radius-independent error
bound throughout the upper half-plane. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def barnesPeriodicPhase (a : ℝ) (w : ℂ) : ℂ := 2*(Real.pi:ℂ)*I*(a:ℂ)*w

noncomputable def barnesPeriodic (a : ℝ) (w : ℂ) : ℂ :=
  (1-Complex.exp (barnesPeriodicPhase (a+1) w))/(1-Complex.exp (barnesPeriodicPhase a w))

theorem barnesPeriodicPhase_re (a : ℝ) (w : ℂ) : (barnesPeriodicPhase a w).re = -(2*Real.pi*a*w.im) := by
  have r : (2:ℂ).re = 2 := by norm_num
  have i : (2:ℂ).im = 0 := by norm_num
  simp only [barnesPeriodicPhase,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,r,i,
    mul_one,zero_mul,mul_zero,sub_zero,zero_sub,add_zero,zero_add]

private theorem norm_one_sub_exp_neg_sharp {z : ℂ} (hz : 0 ≤ z.re) : ‖1-Complex.exp (-z)‖ ≤ ‖z‖ := by
  let F (x : ℝ) := Complex.exp (-(z*(x:ℂ)))
  let D (x : ℝ) := Complex.exp (-(z*(x:ℂ)))*(-z)
  have d (x : ℝ) : HasDerivAt F (D x) x := by
    have a : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have p := ((a.const_mul z).neg).cexp
    simpa only [F,D,mul_one,Pi.neg_apply] using p
  have b (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ‖D x‖ ≤ ‖z‖ := by
    unfold D
    rw [norm_mul,norm_neg,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz hx.1)))
  have E := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Icc (0:ℝ) 1) => (d x).hasDerivWithinAt) b (convex_Icc 0 1)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  simpa only [F,ofReal_zero,ofReal_one,mul_one,mul_zero,neg_zero,Complex.exp_zero,
    zero_sub,norm_neg,norm_one,mul_one] using E

theorem barnesPeriodic_denominator_ne {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    1-Complex.exp (barnesPeriodicPhase a w) ≠ 0 := by
  have B : ‖Complex.exp (barnesPeriodicPhase a w)‖ < 1 := by
    rw [norm_exp,Real.exp_lt_one_iff,barnesPeriodicPhase_re]
    exact neg_neg_of_pos (by positivity)
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at B
  exact (lt_irrefl 1) B

private theorem barnesPeriodic_sub_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    barnesPeriodic a w-1 =
      Complex.exp (barnesPeriodicPhase a w)*(1-Complex.exp (barnesPeriodicPhase 1 w))/
        (1-Complex.exp (barnesPeriodicPhase a w)) := by
  unfold barnesPeriodic
  rw [show barnesPeriodicPhase (a+1) w = barnesPeriodicPhase a w+barnesPeriodicPhase 1 w by
    unfold barnesPeriodicPhase
    rw [ofReal_add]
    ring,Complex.exp_add]
  field_simp [barnesPeriodic_denominator_ne ha hw]
  ring

theorem barnesPeriodic_close {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    ‖barnesPeriodic a w-1‖ ≤ ‖w‖/(a*w.im) := by
  let k := barnesPeriodicPhase a w
  let z := barnesPeriodicPhase 1 w
  let x := 2*Real.pi*a*w.im
  let E := 1-Complex.exp k
  have xp : 0 < x := by unfold x; positivity
  have v : barnesPeriodic a w-1 = Complex.exp k*(1-Complex.exp z)/E :=
    barnesPeriodic_sub_one ha hw
  have e : ‖Complex.exp k‖ = Real.exp (-x) := by rw [norm_exp,barnesPeriodicPhase_re]
  have d : x*Real.exp (-x) ≤ ‖E‖ := by
    have q := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,add_mul,one_mul] at q
    have P := norm_sub_norm_le (1:ℂ) (Complex.exp k)
    rw [norm_one,e] at P
    linarith only [q,P]
  have zz : 0 ≤ (-z).re := by
    rw [neg_re,barnesPeriodicPhase_re,neg_neg]
    positivity
  have s : ‖1-Complex.exp z‖ ≤ (2*Real.pi)*‖w‖ := by
    have h := norm_one_sub_exp_neg_sharp zz
    rw [neg_neg,norm_neg] at h
    refine h.trans_eq ?_
    unfold z barnesPeriodicPhase
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_I,ofReal_one,norm_one,norm_real,
      Real.norm_of_nonneg Real.pi_pos.le,show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  rw [v,norm_div,norm_mul,e]
  calc
    _ ≤ (Real.exp (-x)*((2*Real.pi)*‖w‖))/(x*Real.exp (-x)) := by
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left s (Real.exp_pos _).le)
        (mul_pos xp (Real.exp_pos _)) d
    _ = _ := by
      unfold x
      field_simp [ha.ne',hw.ne',Real.pi_ne_zero,Real.exp_ne_zero _] <;> ring

theorem barnesPeriodic_close_of_large_im {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im)
    (H : 21 ≤ Real.exp (2*Real.pi*a*w.im)) :
    ‖barnesPeriodic a w-1‖ ≤ 1/10 := by
  let x := 2*Real.pi*a*w.im
  let k := barnesPeriodicPhase a w
  let E := 1-Complex.exp k
  have x₀ : 0 < x := by unfold x; positivity
  have ce : ‖Complex.exp k‖ = Real.exp (-x) := by rw [norm_exp,barnesPeriodicPhase_re]
  have l : Real.exp (-x) ≤ 1/21 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) H
  have d : 20/21 ≤ ‖E‖ := by
    have b := norm_sub_norm_le (1:ℂ) (Complex.exp k)
    rw [norm_one,ce] at b
    change 1-Real.exp (-x) ≤ ‖E‖ at b
    linarith only [b,l]
  have c : ‖1-Complex.exp (barnesPeriodicPhase 1 w)‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) (Complex.exp (barnesPeriodicPhase 1 w))
    rw [norm_one,norm_exp,barnesPeriodicPhase_re,mul_one] at h
    exact h.trans (by
      have q := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ 2*Real.pi*w.im by positivity))
      linarith only [q])
  rw [barnesPeriodic_sub_one ha hw]
  change ‖Complex.exp k*(1-Complex.exp (barnesPeriodicPhase 1 w))/E‖ ≤ _
  rw [norm_div,norm_mul,ce]
  exact (div_le_div₀ (by positivity) (mul_le_mul l c (norm_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) < 20/21) d).trans_eq (by norm_num)

private theorem sin_barnes_factor (a : ℝ) (w : ℂ) :
    Complex.sin ((Real.pi:ℂ)*(a:ℂ)*w) =
      Complex.exp (-((Real.pi:ℂ)*(a:ℂ)*w)*I)*(1-Complex.exp (barnesPeriodicPhase a w))*I/2 := by
  let z := (Real.pi:ℂ)*(a:ℂ)*w
  have E : Complex.exp (-z*I)*Complex.exp (barnesPeriodicPhase a w) = Complex.exp (z*I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold z barnesPeriodicPhase
    ring
  change Complex.sin z = _
  rw [Complex.sin,mul_sub,mul_one,E]

theorem barnesPeriodic_sine_ratio {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    Complex.sin ((Real.pi:ℂ)*((a+1:ℝ):ℂ)*w)/Complex.sin ((Real.pi:ℂ)*(a:ℂ)*w) =
      Complex.exp (-((Real.pi:ℂ)*w)*I)*barnesPeriodic a w := by
  let x := -((Real.pi:ℂ)*(a:ℂ)*w)*I
  let y := -((Real.pi:ℂ)*w)*I
  have E : -((Real.pi:ℂ)*((a+1:ℝ):ℂ)*w)*I = x+y := by unfold x y; rw [ofReal_add,ofReal_one]; ring
  have n := barnesPeriodic_denominator_ne ha hw
  rw [sin_barnes_factor,sin_barnes_factor,E,Complex.exp_add,barnesPeriodic]
  change Complex.exp x*Complex.exp y*(1-Complex.exp (barnesPeriodicPhase (a+1) w))*I/2/
    (Complex.exp x*(1-Complex.exp (barnesPeriodicPhase a w))*I/2) =
      Complex.exp y*((1-Complex.exp (barnesPeriodicPhase (a+1) w))/
        (1-Complex.exp (barnesPeriodicPhase a w)))
  field_simp [Complex.exp_ne_zero x,n,I_ne_zero] <;> ring

end GLZ.WaveNodes
