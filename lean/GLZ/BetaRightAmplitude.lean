module

public import GLZ.BetaRightGeometry
public import GLZ.BetaRightProjection
public import GLZ.BetaSectorError
public import GLZ.BetaSectorNumeric
public import GLZ.BinetRayBounds
public import GLZ.BinetRationalScale

/-! The continued Beta factor and both exact Gamma ratios together
stay within a fifth of one on the high radial part of the right window. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex GLZ.Binet

noncomputable def rightBetaLog (a : ℝ) (s : ℂ) : ℂ :=
  rationalBinet ((a:ℂ)*s)-rationalBinet s

noncomputable def rightBetaCommonLog (B : ℝ) (s : ℂ) : ℂ :=
  rationalBinet ((B:ℂ)*s)-rationalBinet (2*((B:ℂ)*s))

theorem rightBetaLog_eq {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.im) :
    scaleStirling a 1 s = Complex.exp (rightBetaLog a s) := by
  rw [scaleStirling_eq_exp_rationalBinet ha one_pos hs,rightBetaLog,ofReal_one,one_mul]

theorem rightBetaCommonLog_eq {B : ℝ} (hB : 0 < B) {s : ℂ} (hs : 0 < s.im) :
    scaleStirling 1 2 ((B:ℂ)*s) = Complex.exp (rightBetaCommonLog B s) := by
  have h : 0 < ((B:ℂ)*s).im := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos hB hs
  rw [scaleStirling_eq_exp_rationalBinet one_pos (by norm_num : (0:ℝ) < 2) h,
    rightBetaCommonLog,ofReal_one,one_mul,ofReal_ofNat]

theorem norm_rightBetaLog_inverse {a h t : ℝ} (ha : 1 ≤ a) (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaLog a (leftBetaRay (-h) t)‖ ≤ ((44/100)/t)*(1-a⁻¹) := by
  let s := leftBetaRay (-h) t
  obtain ⟨u,v⟩ : 0 < s.im ∧ -(42/100)*‖s‖ ≤ s.re := by
    simpa only [ofReal_one,one_mul] using rightBeta_ray_binet hh ht (B := 1) one_pos
  have E := rationalBinet_inverse_radius u v (zero_lt_one.trans_le ha) one_pos
  rw [ofReal_one,one_mul,norm_leftBetaRay ht.le,inv_one,abs_of_nonpos
    (sub_nonpos.mpr (inv_le_one_of_one_le₀ ha)),neg_sub] at E
  exact E

theorem norm_rightBetaLog_small_scale {a h t : ℝ} (ha : 1 ≤ a)
    (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaLog a (leftBetaRay (-h) t)‖ ≤ 2*Real.log a ∧
      ‖rightBetaLog a (leftBetaRay (-h) t)‖ ≤ 2*(a-1) := by
  let s := leftBetaRay (-h) t
  obtain ⟨u,v⟩ : 0 < s.im ∧ -(42/100)*‖s‖ ≤ s.re := by
    simpa only [ofReal_one,one_mul] using rightBeta_ray_binet hh ht (B := 1) one_pos
  have L := rationalBinet_log_radius u v (Real.log a) 0
  rw [Real.exp_log (zero_lt_one.trans_le ha),Real.exp_zero,ofReal_one,one_mul,sub_zero,abs_of_nonneg
    (Real.log_nonneg ha)] at L
  exact ⟨L,L.trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ha)) (by norm_num))⟩

theorem rightBeta_normalized_error_on_ray {g B h t : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (hB : 2 ≤ B) (hh : h ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    ‖betaSectorNormalized g ((B:ℂ)*leftBetaRay (-h) t) rightBetaTimeDirection-1‖ ≤ 3/20 := by
  let s := leftBetaRay (-h) t
  let w := (B:ℂ)*s
  have bp : 0 < B := by linarith only [hB]
  have tp : 0 < t := by linarith only [ht]
  have n : ‖w‖ = B*t := by unfold w s; rw [norm_mul,norm_real,Real.norm_of_nonneg bp.le,norm_leftBetaRay tp.le]
  have r : 120 ≤ ‖w‖ := by
    rw [n]
    exact (show (120:ℝ) = 2*60 by norm_num).le.trans (mul_le_mul hB ht (by norm_num) bp.le)
  obtain ⟨H,J⟩ := rightBeta_ray_projection hh tp bp
  have p : 0 < (w*rightBetaTimeDirection).re :=
    (mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 120).trans_le r)).trans_le H
  exact (betaSectorNormalized_error hg rightBetaTimeDirection_mem norm_rightBetaTimeDirection p J).trans
    (betaSector_error_mass_le r H)

theorem norm_rightBetaCombinedAmplitude_sub_one {g a h t : ℝ}
    (hg : g ∈ Icc (0:ℝ) 1) (ha : 1 ≤ a) (hh : h ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    let s := leftBetaRay (-h) t
    let B := 1+a
    ‖betaSectorNormalized g ((B:ℂ)*s) rightBetaTimeDirection*
      Complex.exp (rightBetaLog a s+rightBetaCommonLog B s)-1‖ ≤ 1/5 := by
  let s := leftBetaRay (-h) t
  let B : ℝ := 1+a
  let w := (B:ℂ)*s
  have B₂ : 2 ≤ B := by unfold B; linarith only [ha]
  have bp : 0 < B := by linarith only [B₂]
  have tp : 0 < t := by linarith only [ht]
  have W : 120 ≤ ‖w‖ := by
    rw [show ‖w‖ = B*t by unfold w s; rw [norm_mul,norm_real,Real.norm_of_nonneg bp.le,norm_leftBetaRay tp.le]]
    exact (show (120:ℝ) = 2*60 by norm_num).le.trans (mul_le_mul B₂ ht (by norm_num) bp.le)
  have L : ‖rightBetaLog a s‖ ≤ 11/1500 := by
    have l := norm_rightBetaLog_inverse ha hh tp
    have p : 1-a⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans ha))
    refine l.trans ((mul_le_of_le_one_right (by positivity) p).trans ?_)
    apply (div_le_iff₀ tp).mpr
    linarith only [ht]
  obtain ⟨n,R⟩ := rightBeta_ray_binet hh tp bp
  have R₁ := rationalBinet_inverse_radius n R one_pos (by norm_num : (0:ℝ) < 2)
  have bound : ‖rightBetaCommonLog B s‖ ≤ (22/100)/‖w‖ := by
    simp only [ofReal_one,one_mul,ofReal_ofNat,inv_one,
      show |(1:ℝ)-2⁻¹| = 1/2 by norm_num] at R₁
    change ‖rightBetaCommonLog B s‖ ≤ ((44/100)/‖w‖)*(1/2) at R₁
    exact R₁.trans_eq (by ring)
  have M : ‖rightBetaCommonLog B s‖ ≤ 11/6000 := by
    apply bound.trans
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 120) W)).mpr
    linarith only [W]
  apply betaRightAmplitude_near_one (rightBeta_normalized_error_on_ray hg B₂ hh ht)
  exact (norm_add_le _ _).trans (by linarith only [L,M])

end GLZ.WaveNodes
