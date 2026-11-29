module

public import GLZ.BetaRightRotation
public import GLZ.BetaRightModes
public import GLZ.BarnesCorrection
public import GLZ.BetaModePair

/-! The right-window integrals retain the exact parity and a common
positive factor, with both amplitudes measured on the fast scale. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson GLZ.Binet

private theorem imaginary_real_parts (t : ℝ) : (I*(t:ℂ)).re = 0 ∧ (I*(t:ℂ)).im = t := by
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,one_mul,sub_zero,zero_add,and_self]

private theorem scaled_imaginary_parts (B t : ℝ) :
    (((B:ℂ)*(I*(t:ℂ))).re = 0) ∧ (((B:ℂ)*(I*(t:ℂ))).im = B*t) := by
  simp only [mul_re (B:ℂ),mul_im (B:ℂ),ofReal_re,ofReal_im,(imaginary_real_parts t).1,
    (imaginary_real_parts t).2,mul_zero,zero_mul,sub_zero,add_zero,and_self]

private theorem betaSectorLaplace_eq_centered_imaginary {g B t : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    (Bp : 0 < B) (tp : 0 < t) :
    betaSectorLaplace g ((B:ℂ)*(I*(t:ℂ))) rightBetaTimeDirection =
      centeredBeta g ((B:ℂ)*(I*(t:ℂ))) := by
  let ζ := (B:ℂ)*(I*(t:ℂ))
  have p : 0 ≤ ζ.re := (scaled_imaginary_parts B t).1.ge
  symm
  apply centeredBeta_eq_sectorLaplace hg p
  refine ⟨rightBetaTimeDirection_mem,?_⟩
  change 0 < betaSectorLaplaceRate ζ rightBetaTimeDirection
  unfold betaSectorLaplaceRate
  rw [mul_re,rightBetaTimeDirection_parts.1,rightBetaTimeDirection_parts.2]
  simp only [ζ,(scaled_imaginary_parts B t).1,(scaled_imaginary_parts B t).2,zero_mul,zero_sub]
  linarith only [mul_pos Bp tp]

private theorem closedCenteredCoeff_fast_rightBeta {a r t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    let s := I*(t:ℂ)
    closedCenteredCoeff a r s*rightBetaPeriodicDamping 1 s = rightBetaRotationAmplitude a r 1 1 s := by
  let s := I*(t:ℂ)
  let B : ℝ := 1+a
  have Bp : 0 < B := by unfold B; positivity
  have p : 0 < s.im := (imaginary_real_parts t).2.symm ▸ ht
  have E : (a:ℂ)+1 = (B:ℂ) := by push_cast; unfold B; push_cast; ring
  change closedCenteredCoeff a r s*rightBetaPeriodicDamping 1 s = rightBetaRotationAmplitude a r 1 1 s
  unfold closedCenteredCoeff rightBetaRotationAmplitude
  simp only [ofReal_one,one_mul]
  change scaleStirling a 1 s*scaleStirling 1 2 (((a:ℂ)+1)*s)*centeredBeta (betaParameter a r) (((a:ℂ)+1)*s)*
      rightBetaPeriodicDamping 1 s =
    Complex.exp (rightBetaLog a s+rightBetaCommonLog B s)*
      betaSectorLaplace (betaParameter a r) ((B:ℂ)*s) rightBetaTimeDirection*rightBetaPeriodicDamping 1 s
  rw [E,rightBetaLog_eq ha p,rightBetaCommonLog_eq Bp p,
    betaSectorLaplace_eq_centered_imaginary hg Bp ht,Complex.exp_add]

private theorem closedCenteredCoeff_slow_rightBeta {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    let s := I*(t:ℂ)
    closedCenteredCoeff a⁻¹ r ((a:ℂ)*s)*rightBetaPeriodicDamping 1 ((a:ℂ)*s) =
      rightBetaRotationAmplitude a r (-1) a s := by
  let s := I*(t:ℂ)
  let B : ℝ := 1+a
  have Bp : 0 < B := by unfold B; positivity
  have p : 0 < s.im := (imaginary_real_parts t).2.symm ▸ ht
  have P : 0 < ((a:ℂ)*s).im := (scaled_imaginary_parts a t).2.symm ▸ mul_pos ha ht
  have A : (↑(a⁻¹):ℂ)*((a:ℂ)*s) = s := by
    rw [ofReal_inv,← mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr ha.ne'),one_mul]
  have E : ((↑(a⁻¹):ℂ)+1)*((a:ℂ)*s) = (B:ℂ)*s := by
    rw [add_mul,A,one_mul]
    simp only [B,ofReal_add,ofReal_one,add_mul,one_mul]
  have G : barnesPeriodicPhase 1 ((a:ℂ)*s) = barnesPeriodicPhase a s := by
    simp only [barnesPeriodicPhase,ofReal_one,mul_one,mul_assoc]
  change closedCenteredCoeff a⁻¹ r ((a:ℂ)*s)*rightBetaPeriodicDamping 1 ((a:ℂ)*s) =
    rightBetaRotationAmplitude a r (-1) a s
  unfold closedCenteredCoeff rightBetaRotationAmplitude rightBetaPeriodicDamping
  simp only [ofReal_neg,ofReal_one,neg_mul,one_mul]
  change scaleStirling a⁻¹ 1 ((a:ℂ)*s)*scaleStirling 1 2 (((↑(a⁻¹):ℂ)+1)*((a:ℂ)*s))*
      centeredBeta (betaParameter a⁻¹ r) (((↑(a⁻¹):ℂ)+1)*((a:ℂ)*s))*
      (1-Complex.exp (barnesPeriodicPhase 1 ((a:ℂ)*s)))⁻¹ =
    Complex.exp (-rightBetaLog a s+rightBetaCommonLog B s)*
      betaSectorLaplace (betaParameter a r) ((B:ℂ)*s) rightBetaTimeDirection*
      (1-Complex.exp (barnesPeriodicPhase a s))⁻¹
  rw [E,betaParameter_reciprocal ha hr.le,betaSectorLaplace_eq_centered_imaginary hg Bp ht,
    scaleStirling_eq_exp_rationalBinet (inv_pos.mpr ha) one_pos P,ofReal_one,one_mul,A,
    rightBetaCommonLog_eq Bp p,G,Complex.exp_add,rightBetaLog,neg_sub]

private theorem imaginaryBetaMode_eq_damped {b r t : ℝ} (N : ℕ) :
    imaginaryBetaMode N b r t =
      (t:ℂ)^N*Complex.exp (-(frequency (-clock b r) 0*I)*(t:ℂ))*
        (closedCenteredCoeff b r (I*(t:ℂ))*rightBetaPeriodicDamping 1 (I*(t:ℂ))) := by
  have E : -(frequency (-clock b r) 0*I)*(t:ℂ) =
      I*((clock b r*t:ℝ):ℂ)+((-Real.pi*t:ℝ):ℂ) := by
    rw [frequency]
    push_cast
    norm_num
    calc
      _ = ((clock b r:ℂ)*I+(Real.pi:ℂ)*(I*I))*(t:ℂ) := by ring
      _ = _ := by rw [← pow_two,I_sq]; ring
  rw [imaginaryBetaMode,oddDamping,ofReal_div,ofReal_sub,ofReal_one,rightBetaPeriodicDamping,
    barnesPeriodic_imaginary_one,E,Complex.exp_add,ofReal_exp,ofReal_exp,div_eq_mul_inv]
  ring

private theorem barnesImaginaryDensity_rightBeta_fast {N : ℕ} {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    barnesImaginaryDensity N a r t =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*I^N*
        rotatedIntegrand (rightBetaRotationAmplitude a r 1 1) N (frequency (-clock a r) 0) I t := by
  rw [barnesImaginaryDensity_eq ha hr ht,imaginaryBetaMode_eq_damped N,
    closedCenteredCoeff_fast_rightBeta ha ht hg]
  unfold rotatedIntegrand
  rfl

private theorem barnesSlowScaledDensity_rightBeta {N : ℕ} {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    barnesSlowScaledDensity N a r t =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*I^N*
        rotatedIntegrand (rightBetaRotationAmplitude a r (-1) a) N
          ((a:ℂ)*frequency (-clock a⁻¹ r) 0) I t := by
  have W : betaConstantLog a⁻¹ = betaConstantLog a-Real.log a := by
    rw [betaConstantLog,betaConstantLog,Real.log_inv]
    ring
  have A : ((2*Real.pi*Real.exp (betaConstantLog a⁻¹):ℝ):ℂ) =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)/(a:ℂ) := by
    rw [W,Real.exp_sub,Real.exp_log ha]
    simp only [ofReal_mul,ofReal_div,mul_div_assoc]
  rw [barnesSlowScaledDensity_eq N ha hr,barnesImaginaryDensity_eq (inv_pos.mpr ha) hr (mul_pos ha ht),
    imaginaryBetaMode_eq_damped N,A]
  simp only [ofReal_mul]
  rw [show I*((a:ℂ)*(t:ℂ)) = (a:ℂ)*(I*(t:ℂ)) by ring,closedCenteredCoeff_slow_rightBeta ha hr ht hg]
  unfold rotatedIntegrand
  rw [show -(frequency (-clock a⁻¹ r) 0*I)*((a:ℂ)*(t:ℂ)) =
    -(((a:ℂ)*frequency (-clock a⁻¹ r) 0)*I)*(t:ℂ) by ring,mul_pow]
  field_simp [ofReal_ne_zero.mpr ha.ne'] <;> ring

theorem barnesImaginaryIntegral_rightBeta {N : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    barnesImaginaryIntegral N a r =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*(-I)*
        rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N (frequency (-clock a r) 0) I := by
  rw [barnesImaginaryIntegral,rotatedLaplace,mul_assoc,← mul_assoc (-I),pow_succ' I,← mul_assoc (-I),
    neg_mul,← pow_two,I_sq,neg_neg,one_mul,← mul_assoc,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => barnesImaginaryDensity_rightBeta_fast ha hr ht hg)

theorem barnesSlowScaledIntegral_rightBeta {N : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    ((a:ℂ)^N)⁻¹*barnesImaginaryIntegral N a⁻¹ r =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*(-I)*
        rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N
          ((a:ℂ)*frequency (-clock a⁻¹ r) 0) I := by
  have B : (∫ t in Ioi (0:ℝ), barnesSlowScaledDensity N a r t) =
      ((a:ℂ)^N)⁻¹*barnesImaginaryIntegral N a⁻¹ r := by
    simp_rw [barnesSlowScaledDensity_eq N ha hr]
    rw [integral_const_mul,integral_const_mul,integral_comp_mul_left_Ioi _ _ ha,mul_zero,Complex.real_smul,
      ofReal_inv,← mul_assoc (a:ℂ),mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'),one_mul,barnesImaginaryIntegral]
  rw [← B,rotatedLaplace,mul_assoc,← mul_assoc (-I),pow_succ' I,← mul_assoc (-I),
    neg_mul,← pow_two,I_sq,neg_neg,one_mul,← mul_assoc,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => barnesSlowScaledDensity_rightBeta ha hr ht hg)

private theorem rightBeta_frequency_im (h : ℝ) : (frequency h 0*I).re = Real.pi := by
  norm_num [frequency,mul_re,mul_im,add_im,ofReal_re,ofReal_im,I_re,I_im]

theorem pencil_eq_rightBeta_rotated {N : ℕ} (hN : 2 ≤ N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) :
    let h := clock a r
    let z := leftBetaRay (-h) 1
    let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N (frequency (-h) 0) z
    let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N
      ((a:ℂ)*frequency (-clock a⁻¹ r) 0) (if a ≤ 2 then z else I)
    Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) =
      -((1+r)^(2*N+1)*(a/(a-1))^N*(2*Real.pi*Real.exp (betaConstantLog a)))*
        (F+(-1:ℂ)^N*S).re := by
  let h := clock a r
  let z := leftBetaRay (-h) 1
  let W := frequency (-h) 0
  let V := (a:ℂ)*frequency (-clock a⁻¹ r) 0
  let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N W z
  let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N V (if a ≤ 2 then z else I)
  let C : ℝ := 2*Real.pi*Real.exp (betaConstantLog a)
  let P := (a/(a-1))^N
  have ap := zero_lt_one.trans ha
  have hg := rightBeta_parameter_mem ha.le hr hc
  have zM := rightBetaRay_mem_window hc
  have wz : 0 < (W*z).re := by rw [leftBetaRay_carrier,ofReal_re]; exact betaClockNorm_pos _
  have wi : 0 < (W*I).re := by rw [rightBeta_frequency_im]; exact Real.pi_pos
  have vi : 0 < (V*I).re := by
    rw [mul_assoc,mul_re (a:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero,rightBeta_frequency_im]
    exact mul_pos ap Real.pi_pos
  have B : barnesImaginaryIntegral N a r = (C:ℂ)*(-I)*F := by
    rw [barnesImaginaryIntegral_rightBeta ap hr hg,rightBetaRotation_eq ap one_pos hg hN zM wz wi]
  have R : ((a:ℂ)^N)⁻¹*barnesImaginaryIntegral N a⁻¹ r = (C:ℂ)*(-I)*S := by
    rw [barnesSlowScaledIntegral_rightBeta ap hr hg]
    by_cases H : a ≤ 2
    · have L : 0 < (V*z).re := by
        have f := leftBetaRay_slow_frequency a r z 0
        norm_num at f
        rw [show V*z = frequency (-clock a⁻¹ r) 0*((a:ℂ)*z) by unfold V; ring,f,add_re]
        have b := (rightBeta_principal_frequency ha H hr hc (t := 1) (by norm_num)).1
        exact add_pos_of_pos_of_nonneg wz (le_trans (by positivity) b)
      unfold S
      rw [ite_eq_left H,rightBetaRotation_eq ap ap hg hN zM L vi]
    · simp only [S,ite_eq_right H,C,V]
  have E : (↑(-(1/(a-1)):ℝ):ℂ)^N =
      (P:ℂ)*(-1:ℂ)^N*((a:ℂ)^N)⁻¹ := by
    have e : (↑(-(1/(a-1)):ℝ):ℂ) = (↑(a/(a-1):ℝ):ℂ)*(-1)*(a:ℂ)⁻¹ := by
      push_cast
      field_simp [ofReal_ne_zero.mpr ap.ne',ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'] <;> ring
    rw [e,mul_pow,mul_pow,inv_pow]
    simp only [P,ofReal_pow]
  have H := pencil_eq_barnes_imaginary (show 0 < N by omega) ha hr
  dsimp only at H
  rw [B,E,mul_assoc ((P:ℂ)*(-1:ℂ)^N),R,← ofReal_pow] at H
  change _ = (1+r)^(2*N+1)*(((P:ℂ)*((C:ℂ)*(-I)*F)+(P:ℂ)*(-1:ℂ)^N*((C:ℂ)*(-I)*S)).im) at H
  have J : (P:ℂ)*((C:ℂ)*(-I)*F)+(P:ℂ)*(-1:ℂ)^N*((C:ℂ)*(-I)*S) =
      ((P*C:ℝ):ℂ)*(-I*(F+(-1:ℂ)^N*S)) := by simp only [ofReal_mul]; ring
  rw [J] at H
  change Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) =
    -((1+r)^(2*N+1)*P*C)*(F+(-1:ℂ)^N*S).re
  rw [H]
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,mul_im,neg_re,neg_im,I_re,I_im,
    neg_zero,zero_mul,zero_add,neg_one_mul]
  ring

end GLZ.WaveNodes
