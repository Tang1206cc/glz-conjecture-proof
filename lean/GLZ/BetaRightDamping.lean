module

public import GLZ.BetaRightRotation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Compare the two geometric denominators directly. Their difference
retains the factor a-1 needed when the two odd contributions cancel. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

theorem rightBetaRay_im_lower {h t : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    (9/10)*t ≤ (leftBetaRay (-h) t).im := by
  let ρ := betaClockNorm (-h)
  have p : 0 < ρ := betaClockNorm_pos _
  have e := betaClockNorm_right_le hh
  have b : (9/10)*ρ ≤ Real.pi := by linarith only [e,Real.pi_gt_three]
  rw [(leftBetaRay_parts (-h) t).2]
  apply (le_div_iff₀ p).mpr
  have R := mul_le_mul_of_nonneg_right b ht.le
  nlinarith only [R]

theorem norm_rightBetaDamping_ray {b h t : ℝ} (hb : 1 ≤ b) (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaPeriodicDamping b (leftBetaRay (-h) t)‖ ≤ 1+t⁻¹ := by
  let s := leftBetaRay (-h) t
  have p := rightBetaRay_im_lower hh ht
  have sp : 0 < s.im := (mul_pos (by norm_num : (0:ℝ) < 9/10) ht).trans_le p
  have e : t ≤ 2*Real.pi*b*s.im := by
    have B : 5 ≤ 2*Real.pi*b := by
      have q := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*Real.pi by positivity)
      linarith only [q,Real.pi_gt_three]
    have R := mul_le_mul_of_nonneg_right B sp.le
    linarith only [R,p,ht]
  exact (norm_rightBetaPeriodicDamping (zero_lt_one.trans_le hb) sp).trans
    (add_le_add_right (inv_anti₀ ht e) 1)

private theorem rightBetaDamping_sub_one {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.im) :
    rightBetaPeriodicDamping b s-1 =
      Complex.exp (barnesPeriodicPhase b s)*rightBetaPeriodicDamping b s := by
  unfold rightBetaPeriodicDamping
  have e := barnesPeriodic_denominator_ne hb hs
  field_simp [e]
  ring

private theorem rightBetaDamping_difference {a : ℝ} (ha : 1 < a) {s : ℂ} (hs : 0 < s.im) :
    rightBetaPeriodicDamping a s-rightBetaPeriodicDamping 1 s =
      Complex.exp (barnesPeriodicPhase 1 s)*(Complex.exp (barnesPeriodicPhase (a-1) s)-1)*
        rightBetaPeriodicDamping a s*rightBetaPeriodicDamping 1 s := by
  unfold rightBetaPeriodicDamping
  have e := barnesPeriodic_denominator_ne (zero_lt_one.trans ha) hs
  have f := barnesPeriodic_denominator_ne one_pos hs
  have S : barnesPeriodicPhase a s = barnesPeriodicPhase 1 s+barnesPeriodicPhase (a-1) s := by
    unfold barnesPeriodicPhase
    push_cast
    ring
  have E := Complex.exp_add (barnesPeriodicPhase 1 s) (barnesPeriodicPhase (a-1) s)
  rw [← S] at E
  field_simp [e,f]
  rw [E]
  ring

theorem norm_rightBetaDamping_sub_one_ray {h t : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaPeriodicDamping 1 (leftBetaRay (-h) t)-1‖ ≤ Real.exp (-5*t)*(1+t⁻¹) := by
  let s := leftBetaRay (-h) t
  have p := rightBetaRay_im_lower hh ht
  have sp : 0 < s.im := (mul_pos (by norm_num : (0:ℝ) < 9/10) ht).trans_le p
  have e : (barnesPeriodicPhase 1 s).re ≤ -5*t := by
    rw [barnesPeriodicPhase_re,mul_one]
    have b := mul_le_mul_of_nonneg_right Real.pi_gt_three.le sp.le
    linarith only [b,p,ht]
  rw [rightBetaDamping_sub_one one_pos sp,norm_mul,norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr e) (norm_rightBetaDamping_ray le_rfl hh ht) (norm_nonneg _)
    (Real.exp_pos _).le

theorem norm_rightBetaDamping_difference_ray {a h t : ℝ} (ha : 1 < a) (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaPeriodicDamping a (leftBetaRay (-h) t)-rightBetaPeriodicDamping 1 (leftBetaRay (-h) t)‖ ≤
      Real.exp (-5*t)*min 2 (16*(a-1)*t)*(1+t⁻¹)^2 := by
  let s := leftBetaRay (-h) t
  let V := barnesPeriodicPhase (a-1) s
  have p := rightBetaRay_im_lower hh ht
  have sp : 0 < s.im := (mul_pos (by norm_num : (0:ℝ) < 9/10) ht).trans_le p
  have e : (barnesPeriodicPhase 1 s).re ≤ -5*t := by
    rw [barnesPeriodicPhase_re,mul_one]
    have b := mul_le_mul_of_nonneg_right Real.pi_gt_three.le sp.le
    linarith only [b,p,ht]
  have hu : 0 ≤ (-V).re := by
    rw [neg_re,barnesPeriodicPhase_re,neg_neg]
    positivity
  have b := norm_one_sub_exp_neg_le hu
  rw [neg_neg,norm_neg,norm_sub_rev] at b
  have nV : ‖V‖ = 2*Real.pi*(a-1)*t := by
    unfold V barnesPeriodicPhase
    rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_I,norm_real,norm_real,Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (sub_nonneg.mpr ha.le),norm_leftBetaRay ht.le,
      show ‖(2:ℂ)‖ = 2 by norm_num,mul_one]
  rw [nV] at b
  have cap : ‖Complex.exp V-1‖ ≤ min 2 (16*(a-1)*t) := b.trans (min_le_min le_rfl (by
    have U := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (mul_nonneg (sub_nonneg.mpr ha.le) ht.le)
    nlinarith only [U]))
  rw [rightBetaDamping_difference ha sp,norm_mul,norm_mul,norm_mul,norm_exp]
  have D := mul_le_mul (Real.exp_le_exp.mpr e) cap (norm_nonneg _) (Real.exp_pos _).le
  have H := mul_le_mul D (norm_rightBetaDamping_ray ha.le hh ht) (norm_nonneg _) (by positivity)
  exact (mul_le_mul H (norm_rightBetaDamping_ray le_rfl hh ht) (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

theorem rightBeta_large_radius_exp {t : ℝ} (ht : 60 ≤ t) : t*Real.exp (-5*t) ≤ 1/10000 := by
  have tp : 0 < t := by linarith
  have q := Real.pow_div_factorial_le_exp (5*t) (show 0 ≤ 5*t by positivity) 3
  have H := mul_le_mul_of_nonneg_right q (Real.exp_pos (-5*t)).le
  rw [← Real.exp_add,show 5*t+ -5*t = 0 by ring,Real.exp_zero] at H
  norm_num at H
  rw [show -(5*t) = -5*t by ring] at H
  have D : t*Real.exp (-5*t) ≤ 6/(125*t^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 125*t^2)).mpr
    nlinarith only [H]
  exact D.trans ((div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 60) ht 2]))

end GLZ.WaveNodes
