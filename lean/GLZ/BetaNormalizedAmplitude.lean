module

public import GLZ.BetaLaplaceBoundary
public import GLZ.BinetScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Normalization and numerical bounds for the common Beta amplitude
and the separate Binet factors of the two waves. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.Binet

noncomputable def normalizedBetaAmplitude (g : ℝ) (u : ℂ) : ℂ :=
  (centeredBeta g u/((betaDensityLeading g:ℂ)*betaLaplacePrincipal u))*scaleStirling 1 2 u

private theorem moment_zero_norm_bound {u : ℂ} (hu : 0 < u.re) {R : ℝ} (hR : 0 < R) (hr : R ≤ ‖u‖) :
    ‖moment 0 u‖ ≤ 1/(6*R) := by
  have h := norm_mul_moment_zero hu
  rw [norm_mul] at h
  apply (le_div_iff₀ (by positivity : 0 < 6*R)).mpr
  have L := mul_le_mul_of_nonneg_right hr (norm_nonneg (moment 0 u))
  nlinarith only [h,L]

theorem betaBranchLog_norm_small {a : ℝ} (ha : 1 ≤ a) {s : ℂ}
    (hs : 0 < s.re) (hS : 20 ≤ ‖s‖) :
    ‖betaBranchLog a s‖ ≤ 17/1000 := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have ap : 0 < ((a:ℂ)*s).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hp hs
  have n : ‖s‖ ≤ ‖(a:ℂ)*s‖ := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hp.le]
    exact le_mul_of_one_le_left (norm_nonneg _) ha
  unfold betaBranchLog
  apply (norm_sub_le _ _).trans
  have H := add_le_add (moment_zero_norm_bound ap (by norm_num : (0:ℝ) < 20) (hS.trans n))
    (moment_zero_norm_bound hs (by norm_num : (0:ℝ) < 20) hS)
  exact H.trans (by norm_num)

theorem betaBranchLog_norm_speed {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    2*‖betaBranchLog a s‖ ≤ a-1 := by
  have a₀ : 0 < a := zero_lt_one.trans_le ha
  have h := norm_scaled_moment_difference a₀ one_pos hs
  rw [ofReal_one,one_mul,Real.log_one,sub_zero,abs_of_nonneg (Real.log_nonneg ha)] at h
  exact (show 2*‖betaBranchLog a s‖ ≤ Real.log a by unfold betaBranchLog; linarith only [h]).trans
    (Real.log_le_sub_one_of_pos a₀)

theorem normalizedBetaAmplitude_close {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {u : ℂ}
    (hu : 0 < u.re) (hU : 40 ≤ ‖u‖)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope g t|) ≤ 4) :
    ‖normalizedBetaAmplitude g u-1‖ ≤ 38/100 := by
  let D := Real.sqrt Real.pi*Real.sqrt ‖u‖
  have dp : 0 < D := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
  have d : (100/9:ℝ) ≤ D := by
    unfold D
    rw [← Real.sqrt_mul Real.pi_pos.le]
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have h := mul_le_mul Real.pi_gt_d2.le hU (by norm_num : 0 ≤ (40:ℝ)) Real.pi_pos.le
    linarith only [h]
  have u₀ : u ≠ 0 := by intro e; rw [e,zero_re] at hu; exact (lt_irrefl _ hu)
  let R := centeredBeta g u/((betaDensityLeading g:ℂ)*betaLaplacePrincipal u)
  have a : ‖R-1‖ ≤ 9/25 := by
    apply (betaLaplace_relative_error hg hu.le u₀ V).trans
    apply (div_le_iff₀ dp).mpr
    linarith only [V₀,d]
  let M := moment 0 u-moment 0 (2*u)
  have up : 0 < (2*u).re := by
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos (by norm_num) hu
  have ub : (80:ℝ) ≤ ‖2*u‖ := by
    rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    linarith only [hU]
  have b : ‖M‖ ≤ 1/160 := by
    exact (norm_sub_le _ _).trans ((add_le_add (moment_zero_norm_bound hu (by norm_num) hU)
      (moment_zero_norm_bound up (by norm_num) ub)).trans (by norm_num))
  have c : ‖Complex.exp M-1‖ ≤ 1/80 := (Complex.norm_exp_sub_one_le
    (b.trans (by norm_num))).trans (by linarith only [b])
  have e : ‖Complex.exp M‖ ≤ 81/80 := by
    have z := norm_add_le (Complex.exp M-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at z
    linarith only [z,c]
  unfold normalizedBetaAmplitude
  rw [scaleStirling_eq_exp_moments (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2) hu,
    ofReal_one,one_mul,ofReal_ofNat]
  change ‖R*Complex.exp M-1‖ ≤ _
  rw [show R*Complex.exp M-1 = (R-1)*Complex.exp M+(Complex.exp M-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul a e (norm_nonneg _) (by norm_num)) c).trans (by norm_num)

end GLZ.WaveNodes
