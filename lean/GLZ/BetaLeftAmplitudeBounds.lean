module

public import GLZ.BetaLeftModeGeometry

/-! The common normalized Beta amplitude has at most an inverse
square-root singularity at the radial origin. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.Binet

theorem leftBetaParameter_mem {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hc : clock a r ≤ 0) :
    betaParameter a r ∈ Icc (0:ℝ) (71/100) := by
  have g : 0 ≤ betaParameter a r := by
    have ap : 0 < a := by linarith only [ha]
    unfold betaParameter
    positivity
  have q := betaParameter_sq_lt_half_of_clock_nonpos ha hr hc
  exact ⟨g,(sq_le_sq₀ g (by norm_num)).mp (q.le.trans (by norm_num))⟩

theorem leftBetaRay_re_pos {H t : ℝ} (hH : 0 < H) (ht : 0 < t) :
    0 < (leftBetaRay H t).re := by
  rw [(leftBetaRay_parts H t).1]
  exact div_pos (mul_pos hH ht) (betaClockNorm_pos H)

theorem norm_leftBetaAmplitude_le {a r t : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hc : clock a r < 0) (ht : 0 < t)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4) :
    let s := leftBetaRay (-clock a r) t
    ‖normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s)‖ ≤ 2+4/Real.sqrt t := by
  let g := betaParameter a r
  let s := leftBetaRay (-clock a r) t
  let u := ((a:ℂ)+1)*s
  let D := Real.sqrt Real.pi*Real.sqrt ‖u‖
  let R := centeredBeta g u/((betaDensityLeading g:ℂ)*betaLaplacePrincipal u)
  have p : 0 < (a+1:ℝ) := by linarith
  have sr : 0 < s.re := leftBetaRay_re_pos (neg_pos.mpr hc) ht
  have up : 0 < u.re := by
    simpa only [u,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos p sr
  have un : u ≠ 0 := by intro e; rw [e,zero_re] at up; exact (lt_irrefl _ up)
  have U : 2*t ≤ ‖u‖ := by
    unfold u
    rw [norm_mul,← ofReal_one,← ofReal_add,norm_real,Real.norm_of_nonneg p.le,norm_leftBetaRay ht.le]
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le
  have d : 2*Real.sqrt t ≤ D := by
    unfold D
    rw [← Real.sqrt_mul Real.pi_pos.le]
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt ht.le]
    calc
      _ = 2*(2*t) := by ring
      _ ≤ Real.pi*‖u‖ := mul_le_mul (by linarith only [Real.pi_gt_three]) U (by positivity) Real.pi_pos.le
  have dp : 0 < D := (mul_pos (by norm_num : (0:ℝ) < 2) (Real.sqrt_pos.mpr ht)).trans_le d
  have R₀ := betaLaplace_relative_error (leftBetaParameter_mem ha hr hc.le) up.le un V
  change ‖R-1‖ ≤ _/D at R₀
  have R₁ : ‖R‖ ≤ 1+2/Real.sqrt t := by
    have q := norm_add_le (R-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at q
    have S : (4:ℝ)/D ≤ 2/Real.sqrt t := by
      have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht)) d
      exact h.trans_eq (by ring)
    linarith only [q,R₀.trans ((div_le_div_of_nonneg_right V₀ dp.le).trans S)]
  have w : ‖scaleStirling 1 2 u‖ ≤ 2 := by
    have q := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have L := norm_scaleStirling_le (by norm_num : (0:ℝ) < 1)
      (by norm_num : (0:ℝ) < 2) up.le un
    rw [Real.log_one,zero_sub,abs_neg,abs_of_nonneg q] at L
    exact (L.trans (Real.exp_le_exp.mpr (by linarith only [q]))).trans_eq
      (Real.exp_log (by norm_num : (0:ℝ) < 2))
  change ‖R*scaleStirling 1 2 u‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ ‖R‖*2 := mul_le_mul_of_nonneg_left w (norm_nonneg R)
    _ ≤ (1+2/Real.sqrt t)*2 := mul_le_mul_of_nonneg_right R₁ (by norm_num)
    _ = _ := by ring

end GLZ.WaveNodes
