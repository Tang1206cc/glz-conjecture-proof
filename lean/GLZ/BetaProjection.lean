module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantitative real projections of the two principal Beta waves,
including the vanishing difference in odd orders. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

theorem damping_lower {x : ℝ} (hx : 0 ≤ x) :
    (5/8:ℝ)*min 1 x ≤ 1-Real.exp (-x) := by
  have e : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 3/8)]
    linarith [Real.exp_one_gt_d9]
  rcases le_or_gt x 1 with h | h
  · rw [min_eq_right h]
    have H := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-1:ℝ))
      (sub_nonneg.mpr h) hx (by ring : (1-x)+x=1)
    simp only [smul_eq_mul,mul_zero,mul_neg,mul_one,zero_add,Real.exp_zero] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left e hx]
  · rw [min_eq_left h.le,mul_one]
    linarith [((Real.exp_le_exp.mpr (neg_le_neg h.le)).trans e)]

theorem damped_real_part {z : ℂ} {ε : ℝ} (hε : |ε| ≤ 1) :
    1-Real.exp (-z.re) ≤ (1+(ε:ℂ)*Complex.exp (-z)).re := by
  rw [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    Complex.exp_re,neg_re,neg_im,Real.cos_neg]
  have B : |ε*Real.cos z.im| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hε (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have H := mul_le_mul_of_nonneg_right (abs_le.mp B).1 (Real.exp_pos (-z.re)).le
  nlinarith only [H]

theorem damped_wedge_of_nonneg {z : ℂ} {ε k : ℝ} (hε : |ε| ≤ 1) (hk : 0 ≤ k)
    (hz : |z.im| ≤ k*z.re) :
    |(1+(ε:ℂ)*Complex.exp (-z)).im| ≤ k*(1+(ε:ℂ)*Complex.exp (-z)).re := by
  let w := 1+(ε:ℂ)*Complex.exp (-z)
  let d := Real.exp (-z.re)
  have I : w.im = -(ε*(d*Real.sin z.im)) := by
    dsimp only [w,d]
    rw [add_im,one_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,zero_add,
      Complex.exp_im,neg_re,neg_im,Real.sin_neg]
    ring
  have E : z.re*d ≤ 1-d := by
    have T := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z.re) (Real.exp_pos (-z.re)).le
    rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at T
    linarith
  change |w.im| ≤ k*w.re
  calc
    _ = |ε| * (d*|Real.sin z.im|) := by rw [I,abs_neg,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    _ ≤ d*|Real.sin z.im| := mul_le_of_le_one_left (by positivity) hε
    _ ≤ d*|z.im| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (Real.exp_pos _).le
    _ ≤ d*(k*z.re) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ ≤ k*w.re := by
      have R : 1-d ≤ w.re := damped_real_part hε
      nlinarith only [mul_le_mul_of_nonneg_left (E.trans R) hk]

private theorem damped_wedge {z : ℂ} {ε : ℝ} (hε : |ε| ≤ 1)
    (hz : |z.im| ≤ (13/25:ℝ)*z.re) :
    |(1+(ε:ℂ)*Complex.exp (-z)).im| ≤ (13/25:ℝ)*(1+(ε:ℂ)*Complex.exp (-z)).re :=
  damped_wedge_of_nonneg hε (by norm_num) hz

private theorem scaled_amplitude {μ L : ℂ} (hμ : ‖μ-1‖ ≤ 38/100) (hL : ‖L‖ ≤ 17/1000) :
    ‖μ*Complex.exp L-1‖ ≤ 427/1000 := by
  have E := Complex.norm_exp_sub_one_le (show ‖L‖ ≤ 1 by linarith)
  have a : ‖Complex.exp L-1‖ ≤ 34/1000 := by linarith
  have b : ‖Complex.exp L‖ ≤ 1034/1000 := by
    have T := norm_add_le (Complex.exp L-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at T
    linarith
  rw [show μ*Complex.exp L-1 = (μ-1)*Complex.exp L+(Complex.exp L-1) by ring]
  exact (norm_add_le _ _).trans (by
    rw [norm_mul]
    linarith [mul_le_mul hμ b (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 38/100)])

private theorem real_projection {V w : ℂ} (hV : ‖V-1‖ ≤ 427/1000)
    (hr : 0 ≤ w.re) (hi : |w.im| ≤ 13/25*w.re) :
    (7/20:ℝ)*w.re ≤ (V*w).re := by
  have V₁ : 573/1000 ≤ V.re := by
    have h := (abs_le.mp ((abs_re_le_norm (V-1)).trans hV)).1
    rw [sub_re,one_re] at h
    linarith
  have V₂ : |V.im| ≤ 427/1000 := by
    simpa only [sub_im,one_im,sub_zero] using (abs_im_le_norm (V-1)).trans hV
  have X := mul_le_mul_of_nonneg_right V₁ hr
  have Y : V.im*w.im ≤ (427/1000)*(13/25*w.re) := calc
    _ ≤ |V.im*w.im| := le_abs_self _
    _ = |V.im| * |w.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul V₂ hi (abs_nonneg _) (by norm_num)
  rw [mul_re]
  nlinarith only [X,Y,hr]

theorem beta_principal_odd_projection {μ L z : ℂ} {β : ℝ} (hβ : 0 ≤ β)
    (hμ : ‖μ-1‖ ≤ 38/100) (hL : ‖L‖ ≤ 17/1000)
    (hx : (949/1000:ℝ)*β ≤ z.re) (hy : |z.im| ≤ (13/25:ℝ)*z.re) :
    (1/5:ℝ)*min 1 β ≤ (μ*Complex.exp L*(1-Complex.exp (-z))).re := by
  let w := 1+((-1:ℝ):ℂ)*Complex.exp (-z)
  have ε : |(-1:ℝ)| ≤ 1 := by norm_num
  have r : 0 ≤ z.re := (mul_nonneg (by norm_num) hβ).trans hx
  have B : (5/8:ℝ)*min 1 z.re ≤ w.re := (damping_lower r).trans (damped_real_part ε)
  have rw₀ : 0 ≤ w.re := (mul_nonneg (by norm_num) (le_min (by norm_num) r)).trans B
  have P := real_projection (scaled_amplitude hμ hL) rw₀ (damped_wedge ε hy)
  have C : (949/1000:ℝ)*min 1 β ≤ min 1 z.re := by
    apply le_min
    · linarith [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) β) (by norm_num : (0:ℝ) ≤ 949/1000)]
    · exact (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) β) (by norm_num)).trans hx
  have non : 0 ≤ min 1 β := le_min (by norm_num) hβ
  have Q : (1/5:ℝ)*min 1 β ≤ (μ*Complex.exp L*w).re := by
    nlinarith only [mul_le_mul_of_nonneg_left C (by norm_num : (0:ℝ) ≤ 35/160),
      mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ) ≤ 7/20),P,non]
  simpa only [w,ofReal_neg,ofReal_one,neg_mul,one_mul,sub_eq_add_neg] using Q

theorem beta_principal_even_projection {μ L z : ℂ}
    (hμ : ‖μ-1‖ ≤ 38/100) (hL : ‖L‖ ≤ 17/1000)
    (hx : 0 ≤ z.re) (hy : |z.im| ≤ (13/25:ℝ)*z.re) :
    (1/5:ℝ) ≤ (μ*Complex.exp L*(1+Complex.exp (-z))).re := by
  let w := 1+((1:ℝ):ℂ)*Complex.exp (-z)
  have ε : |(1:ℝ)| ≤ 1 := by norm_num
  have B : 5/8 ≤ w.re := by
    by_cases h : z.re ≤ 1
    · have Y : |z.im| ≤ 13/25 := hy.trans (by linarith)
      have C : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(abs_le.mp Y).1,Real.pi_gt_three],by linarith [(abs_le.mp Y).2,Real.pi_gt_three]⟩
      unfold w
      rw [ofReal_one,one_mul,add_re,one_re,Complex.exp_re,neg_im,Real.cos_neg]
      linarith [mul_nonneg (Real.exp_pos (-z).re).le C]
    · have D := (damping_lower hx).trans (damped_real_part (z := z) ε)
      rwa [min_eq_left (le_of_not_ge h),mul_one] at D
  have P := real_projection (scaled_amplitude hμ hL) (show 0 ≤ w.re by linarith) (damped_wedge ε hy)
  have Q : (1/5:ℝ) ≤ (μ*Complex.exp L*w).re := by linarith
  simpa only [w,ofReal_one,one_mul] using Q

end GLZ.WaveNodes
