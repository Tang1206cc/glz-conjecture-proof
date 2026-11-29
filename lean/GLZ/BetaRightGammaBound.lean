module

public import GLZ.BetaRightAmplitude
public import GLZ.BinetImaginary
public import GLZ.RationalExpHorner
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Comparison with the imaginary axis bounds the fast Stirling ratio
uniformly even when the velocity contrast is unbounded. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.Binet GLZ.RationalIntervals

theorem norm_exp_rightBetaCommonLog_le {B : ℝ} (Bp : 0 < B) {w : ℂ}
    (ip : 0 < w.im) (hr : -(42/100)*‖w‖ ≤ w.re) :
    ‖Complex.exp (rightBetaCommonLog B w)‖ ≤ 4 := by
  let z := (B:ℂ)*w
  have zp : 0 < z.im := by
    simpa only [z,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos Bp ip
  have r : -(42/100)*‖z‖ ≤ z.re := by
    simp only [z,norm_mul,Complex.norm_of_nonneg Bp.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hr Bp.le]
  have L := rationalBinet_log_radius zp r 0 (Real.log 2)
  rw [Real.exp_zero,Real.exp_log (by norm_num : (0:ℝ) < 2),ofReal_one,ofReal_ofNat,one_mul,
    zero_sub,abs_neg,abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))] at L
  change ‖rightBetaCommonLog B w‖ ≤ 2*Real.log 2 at L
  rw [norm_exp]
  apply (Real.exp_le_exp.mpr ((re_le_norm _).trans L)).trans_eq
  rw [show (2:ℝ)*Real.log 2 = Real.log 2+Real.log 2 by ring,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem norm_exp_rightBetaLog_small_le {a h t : ℝ} (ha : 1 ≤ a) (ha₂ : a ≤ 2)
    (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    let L := rightBetaLog a (leftBetaRay (-h) t)
    L.re ≤ 2*Real.log a ∧ (-L).re ≤ 2*Real.log a ∧
      ‖Complex.exp L‖ ≤ 4 ∧ ‖Complex.exp (-L)‖ ≤ 4 := by
  let L := rightBetaLog a (leftBetaRay (-h) t)
  have p := (norm_rightBetaLog_small_scale ha hh ht).1
  have x : L.re ≤ 2*Real.log a := (re_le_norm L).trans p
  have y : (-L).re ≤ 2*Real.log a := (re_le_norm (-L)).trans (norm_neg L ▸ p)
  have ap := zero_lt_one.trans_le ha
  have q : Real.exp (2*Real.log a) ≤ 4 := by
    rw [show (2:ℝ)*Real.log a = Real.log a+Real.log a by ring,Real.exp_add,Real.exp_log ap,← pow_two]
    exact (pow_le_pow_left₀ ap.le ha₂ 2).trans_eq (by norm_num)
  exact ⟨x,y,by rw [norm_exp]; exact (Real.exp_le_exp.mpr x).trans q,
    by rw [norm_exp]; exact (Real.exp_le_exp.mpr y).trans q⟩

private theorem rightBetaLog_horizontal {a : ℝ} (ap : 0 < a) {w : ℂ} (ip : 0 < w.im)
    (hl : -w.im/3 ≤ w.re) (hr : w.re ≤ 0) :
    ‖rightBetaLog a w-rightBetaLog a (I*(w.im:ℂ))‖ ≤ 4/3 := by
  let y := w.im
  let Z (x : ℝ) := (x:ℂ)+I*(y:ℂ)
  let R (b x : ℝ) := rationalBinet ((b:ℂ)*Z x)
  let d (b x : ℝ) := (b:ℂ)*deriv rationalBinet ((b:ℂ)*Z x)
  let F (x : ℝ) := rightBetaLog a (Z x)
  have reZ (x : ℝ) : (Z x).re = x := by
    simp only [Z,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,add_zero]
  have imZ (x : ℝ) : (Z x).im = y := by
    simp only [Z,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,one_mul,zero_add]
  have i {b : ℝ} (bp : 0 < b) (x : ℝ) : 0 < ((b:ℂ)*Z x).im := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,imZ] using mul_pos bp ip
  have dr {b : ℝ} (bp : 0 < b) (x : ℝ) : HasDerivAt (R b) (d b x) x := by
    have ZD : HasDerivAt Z 1 x := Complex.ofRealCLM.hasDerivAt.add_const _
    have D := ((rationalBinet_deriv (i bp x)).differentiableAt.hasDerivAt).scomp x (ZD.const_mul (b:ℂ))
    change HasDerivAt (R b) (((b:ℂ)*1)*deriv rationalBinet ((b:ℂ)*Z x)) x at D
    simpa only [d,mul_one] using D
  have db {b : ℝ} (bp : 0 < b) (x : ℝ) (hx : x ∈ Icc w.re 0) : ‖d b x‖ ≤ 2/y := by
    have q : y ≤ ‖Z x‖ := imZ x ▸ im_le_norm (Z x)
    have B : -(42/100)*‖(b:ℂ)*Z x‖ ≤ ((b:ℂ)*Z x).re := by
      simp only [norm_mul,Complex.norm_of_nonneg bp.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,reZ]
      have P : -(42/100)*‖Z x‖ ≤ x := by linarith only [hl,hx.1,q,ip]
      nlinarith only [mul_le_mul_of_nonneg_left P bp.le]
    have K := (norm_rationalBinet_deriv_sector (i bp x) B).2
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg bp.le] at K
    unfold d
    rw [norm_mul,Complex.norm_of_nonneg bp.le]
    apply (le_div_iff₀ ip).mpr
    have M := mul_le_mul_of_nonneg_left q (show 0 ≤ b*‖deriv rationalBinet ((b:ℂ)*Z x)‖ by positivity)
    nlinarith only [M,K]
  have dF (x : ℝ) : HasDerivAt F (d a x-d 1 x) x := by
    have E : F = R a-R 1 := by
      funext u
      simp only [F,rightBetaLog,R,Pi.sub_apply,ofReal_one,one_mul]
    rw [E]
    exact (dr ap x).sub (dr one_pos x)
  have qF (x : ℝ) (hx : x ∈ Icc w.re 0) : ‖d a x-d 1 x‖ ≤ 4/y :=
    (norm_sub_le _ _).trans ((add_le_add (db ap x hx) (db one_pos x hx)).trans_eq (by ring))
  have z₁ : Z w.re = w := by
    apply Complex.ext
    · exact reZ _
    · exact imZ _
  have z₀ : Z 0 = I*(y:ℂ) := by simp only [Z,ofReal_zero,zero_add]
  have G := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Icc w.re 0) => (dF x).hasDerivWithinAt) qF (convex_Icc _ _)
    (right_mem_Icc.mpr hr) (left_mem_Icc.mpr hr)
  change ‖rightBetaLog a (Z w.re)-rightBetaLog a (Z 0)‖ ≤ (4/y)*‖w.re-0‖ at G
  rw [z₁,z₀,sub_zero,Real.norm_eq_abs,abs_of_nonpos hr] at G
  apply G.trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ ip).mpr
  linarith only [hl]

theorem norm_exp_rightBetaLog_fast_le {a h t : ℝ} (ha : 1 ≤ a) (hh : h ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) :
    ‖Complex.exp (rightBetaLog a (leftBetaRay (-h) t))‖ ≤ 4 := by
  let w := leftBetaRay (-h) t
  let y := w.im
  let L := rightBetaLog a
  have ap := zero_lt_one.trans_le ha
  have β := betaClockNorm_pos (-h)
  have p : 0 < y := by change 0 < (leftBetaRay (-h) t).im; rw [(leftBetaRay_parts (-h) t).2]; positivity
  have hl : -y/3 ≤ w.re := by
    change -(leftBetaRay (-h) t).im/3 ≤ (leftBetaRay (-h) t).re
    rw [(leftBetaRay_parts (-h) t).1,(leftBetaRay_parts (-h) t).2]
    have e : -(Real.pi*t/betaClockNorm (-h))/3 =
      -(Real.pi/3)*t/betaClockNorm (-h) := by ring
    rw [e]
    apply (div_le_div_iff_of_pos_right β).mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hh.2,Real.pi_gt_three]) ht.le
  have hr : w.re ≤ 0 := by
    change (leftBetaRay (-h) t).re ≤ 0
    rw [(leftBetaRay_parts (-h) t).1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.1) ht.le) β.le
  have Q := norm_scaleStirling_imaginary_le_one one_pos ha p
  have k : 0 < (I*(y:ℂ)).im := by simpa only [mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add] using p
  rw [rightBetaLog_eq ap k,norm_exp,Real.exp_le_one_iff] at Q
  have H := (re_le_norm (L w-L (I*(y:ℂ)))).trans (rightBetaLog_horizontal ap p hl hr)
  rw [sub_re] at H
  have E : (L w).re ≤ 4/3 := by linarith only [H,Q]
  rw [norm_exp]
  apply (Real.exp_le_exp.mpr E).trans
  have b := (expHornerBound_contains (q := 4/3) (by decide +kernel)).2
  have d : (expHornerBound (4/3)).upper ≤ (4:ℚ) := by decide +kernel
  have c := (Rat.cast_le (K := ℝ)).mpr d
  push_cast at b c
  exact b.trans c

end GLZ.WaveNodes
