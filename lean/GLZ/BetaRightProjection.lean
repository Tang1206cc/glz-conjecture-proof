module

public import GLZ.BetaProjection
import Mathlib.Analysis.Real.Pi.Bounds

/-! The improved Beta remainder permits a wider damping sector while
preserving a strict real projection for either parity. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

theorem betaRightAmplitude_near_one {F L : ℂ} (hF : ‖F-1‖ ≤ 3/20) (hL : ‖L‖ ≤ 1/100) :
    ‖F*Complex.exp L-1‖ ≤ 1/5 := by
  have E : ‖Complex.exp L-1‖ ≤ 1/50 := by
    have h := Complex.norm_exp_sub_one_le (hL.trans (by norm_num : (1/100:ℝ) ≤ 1))
    linarith only [h,hL]
  have e : ‖Complex.exp L‖ ≤ 51/50 := by
    have q := norm_add_le (Complex.exp L-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at q
    linarith only [q,E]
  rw [show F*Complex.exp L-1 = (F-1)*Complex.exp L+(Complex.exp L-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have q := mul_le_mul hF e (norm_nonneg _) (by norm_num)
  linarith only [q,E]

private theorem betaRight_real_projection {V w : ℂ} (hV : ‖V-1‖ ≤ 1/5)
    (hr : 0 ≤ w.re) (hi : |w.im| ≤ 2*w.re) :
    (2/5:ℝ)*w.re ≤ (V*w).re := by
  have V₁ : 4/5 ≤ V.re := by
    have h := (abs_le.mp ((abs_re_le_norm (V-1)).trans hV)).1
    rw [sub_re,one_re] at h
    linarith only [h]
  have V₂ : |V.im| ≤ 1/5 := by simpa only [sub_im,one_im,sub_zero] using (abs_im_le_norm (V-1)).trans hV
  have X := mul_le_mul_of_nonneg_right V₁ hr
  have Y : V.im*w.im ≤ (1/5)*(2*w.re) := calc
    _ ≤ |V.im*w.im| := le_abs_self _
    _ = |V.im| * |w.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul V₂ hi (abs_nonneg _) (by norm_num)
  rw [mul_re]
  linarith only [X,Y]

theorem betaRight_odd_projection {V z : ℂ} {β : ℝ} (hV : ‖V-1‖ ≤ 1/5)
    (hβ : 0 ≤ β) (hx : β ≤ z.re) (hy : |z.im| ≤ 2*z.re) :
    (1/5:ℝ)*min 1 β ≤ (V*(1-Complex.exp (-z))).re := by
  let w := 1+((-1:ℝ):ℂ)*Complex.exp (-z)
  have ε : |(-1:ℝ)| ≤ 1 := by norm_num
  have d : (5/8:ℝ)*min 1 β ≤ w.re :=
    (mul_le_mul_of_nonneg_left (min_le_min le_rfl hx) (by norm_num)).trans
      ((damping_lower (hβ.trans hx)).trans (damped_real_part ε))
  have p : 0 ≤ min 1 β := le_min zero_le_one hβ
  have t := betaRight_real_projection hV ((mul_nonneg (by norm_num) p).trans d)
    (damped_wedge_of_nonneg ε (by norm_num) hy)
  have f : (1/5:ℝ)*min 1 β ≤ (V*w).re := by
    linarith only [mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2/5),t,p]
  simpa only [w,ofReal_neg,ofReal_one,neg_mul,one_mul,sub_eq_add_neg] using f

theorem betaRight_even_projection {V z : ℂ} (hV : ‖V-1‖ ≤ 1/5)
    (hy : |z.im| ≤ 2*z.re) :
    (2/15:ℝ) ≤ (V*(1+Complex.exp (-z))).re := by
  let w := 1+Complex.exp (-z)
  have ε : |(1:ℝ)| ≤ 1 := by norm_num
  have D : (1/3:ℝ) ≤ w.re := by
    rcases le_or_gt (1/2:ℝ) z.re with h | h
    · have p : (3/2:ℝ) ≤ Real.exp z.re := by linarith only [Real.add_one_le_exp z.re,h]
      have q : Real.exp (-z.re) ≤ 2/3 := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) p).trans_eq (by norm_num)
      have K : 1-Real.exp (-z.re) ≤ w.re := by simpa only [w,ofReal_one,one_mul] using damped_real_part ε
      linarith only [K,q]
    · have e : |z.im| < Real.pi/2 := by linarith only [Real.pi_gt_three,hy,h]
      have c : 0 < Real.cos z.im := Real.cos_pos_of_mem_Ioo (abs_lt.mp e)
      unfold w
      rw [add_re,one_re,Complex.exp_re,neg_re,neg_im,Real.cos_neg]
      linarith only [mul_nonneg (Real.exp_pos (-z.re)).le c.le]
  have K : |w.im| ≤ 2*w.re := by
    simpa only [w,ofReal_one,one_mul] using damped_wedge_of_nonneg ε (by norm_num) hy
  refine (show (2/15:ℝ) = (2/5)*(1/3) by norm_num).le.trans ?_
  exact (mul_le_mul_of_nonneg_left D (by norm_num : (0:ℝ) ≤ 2/5)).trans
    (betaRight_real_projection hV ((by norm_num : (0:ℝ) ≤ 1/3).trans D) K)

end GLZ.WaveNodes
