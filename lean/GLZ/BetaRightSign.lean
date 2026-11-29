module

public import GLZ.BetaRightMass
public import GLZ.NegativeProbePhase

/-! The exact Beta contour and its Gamma mass bounds give every right
window probe sign for clocks between zero and one. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson GLZ.GammaExpectation

theorem signed_real_of_carrier (j : ℕ) (A : ℝ) (V : ℂ) :
    (-1:ℝ)^j*((A:ℂ)*(-1:ℂ)^j*V).re = A*V.re := by
  rcases Nat.even_or_odd j with h | h
  · simp only [h.neg_one_pow,mul_one,one_mul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  · simp [h.neg_one_pow,mul_re]

private theorem norm_halfPowerCarrier (N : ℕ) (z : ℂ) : ‖halfPowerCarrier N z‖ = 1 := by
  simp [halfPowerCarrier,norm_exp,mul_re]

private theorem rightBeta_fast_normalized_eq (a r t : ℝ) :
    rightBetaNormalizedAt a r 1 1 (leftBetaRay (-clock a r) 1*(t:ℂ)) = rightBetaFastAmplitude a r t := by
  rw [leftBetaRay_mul_real]
  simp only [rightBetaNormalizedAt,rightBetaFastAmplitude,rightBetaFastNormalized,ofReal_one,one_mul]

private theorem rightBeta_slow_rate_imaginary (a r : ℝ) :
    ((((a:ℂ)*frequency (-clock a⁻¹ r) 0)*I)).re = Real.pi*a := by
  rw [mul_assoc]
  simp [frequency,mul_re,mul_im,mul_comm]

private theorem rightBeta_fast_minus_slow_projection {N j : ℕ} (hN : 400 ≤ N) {a r : ℝ} (haa : 2 < a)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1)
    (hphase : shape N*(leftBetaRay (-clock a r) 1).arg = (j:ℝ)*Real.pi) :
    let z := leftBetaRay (-clock a r) 1
    let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N (frequency (-clock a r) 0) z
    let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N ((a:ℂ)*frequency (-clock a⁻¹ r) 0) I
    0 < (-1:ℝ)^j*(F+(-1:ℂ)^N*S).re := by
  let h := clock a r
  let z := leftBetaRay (-h) 1
  let ρ := betaClockNorm (-h)
  let m := shape N
  let W := frequency (-h) 0
  let V := (a:ℂ)*frequency (-clock a⁻¹ r) 0
  let A := rightBetaRadialConstant a r
  let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N W z
  let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N V I
  let J := ∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*rightBetaFastAmplitude a r t
  let M := gammaRadialMass m ρ
  have ha : 1 ≤ a := by linarith only [haa]
  have ap : 0 < a := zero_lt_one.trans_le ha
  have hg := rightBeta_parameter_mem ha hr hc
  have A₀ : 0 < A := rightBetaRadialConstant_pos ap hg
  have M₀ : 0 < M := gammaRadialMass_pos (by unfold m shape; positivity) (betaClockNorm_pos _)
  have w : W*z = (ρ:ℂ) := leftBetaRay_carrier (-h)
  have v : (V*I).re = Real.pi*a := rightBeta_slow_rate_imaginary a r
  have hw : 0 < (W*z).re := by rw [w,ofReal_re]; exact betaClockNorm_pos _
  have hv : 0 < (V*I).re := v.symm ▸ mul_pos Real.pi_pos ap
  have hn : ‖z‖ = 1 := norm_leftBetaRay (by norm_num)
  obtain ⟨iJ,eF⟩ := rightBeta_single_radial (by omega : 2 ≤ N) (sign := 1) ap one_pos hg hn
    (rightBetaRay_mem_window hc) hw
  have normEq (t : ℝ) : rightBetaNormalizedAt a r 1 1 (z*(t:ℂ)) = rightBetaFastAmplitude a r t :=
    rightBeta_fast_normalized_eq a r t
  simp only [w,ofReal_re,ofReal_im,ofReal_zero,mul_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    normEq] at iJ eF
  have f₀ : (9/100)*M ≤ J.re := rightBeta_fast_mass hN ha hr hc iJ
  change F = (A:ℂ)*halfPowerCarrier N z*J at eF
  rw [halfPowerCarrier_at_integer hphase] at eF
  have f : (-1:ℝ)^j*F.re = A*J.re := by rw [eF,signed_real_of_carrier]
  have eS := (rightBeta_single_radial (by omega : 2 ≤ N) (sign := -1) ap ap hg norm_I
    imaginary_mem_rightBetaWindow hv).2
  rw [v] at eS
  have s : ‖S‖ ≤ A*((1/100)*M) := by
    change S = _ at eS
    rw [eS,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg A₀.le,norm_halfPowerCarrier,mul_one]
    exact mul_le_mul_of_nonneg_left (rightBeta_slow_mass hN (v := (V*I).im) haa hr hc) A₀.le
  have b : -(A*((1/100)*M)) ≤ (-1:ℝ)^j*((-1:ℂ)^N*S).re := by
    apply (abs_le.mp ?_).1
    rw [abs_mul,abs_neg_one_pow,one_mul]
    apply (abs_re_le_norm _).trans
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact s
  change 0 < (-1:ℝ)^j*(F+(-1:ℂ)^N*S).re
  rw [add_re,mul_add,f]
  have L := mul_le_mul_of_nonneg_left f₀ A₀.le
  nlinarith only [L,b,mul_pos A₀ M₀]

private theorem rightBeta_coupled_projection {N j : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a)
    (ha₂ : a ≤ 2) (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1)
    (hphase : shape N*(leftBetaRay (-clock a r) 1).arg = (j:ℝ)*Real.pi) :
    let z := leftBetaRay (-clock a r) 1
    let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N (frequency (-clock a r) 0) z
    let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N ((a:ℂ)*frequency (-clock a⁻¹ r) 0) z
    0 < (-1:ℝ)^j*(F+(-1:ℂ)^N*S).re := by
  let h := clock a r
  let z := leftBetaRay (-h) 1
  let ρ := betaClockNorm (-h)
  let m := shape N
  let A := rightBetaRadialConstant a r
  have A₀ : 0 < A := rightBetaRadialConstant_pos (zero_lt_one.trans ha) (rightBeta_parameter_mem ha.le hr hc)
  have M₀ := gammaRadialMass_pos (m := m) (by unfold m shape; positivity) (betaClockNorm_pos (-h))
  have eq := (rightBeta_coupled_radial (by omega : 2 ≤ N) ha ha₂ hr hc ((-1:ℂ)^N)).2
  dsimp only at eq ⊢
  rw [eq,halfPowerCarrier_at_integer hphase,signed_real_of_carrier]
  apply mul_pos A₀
  rcases Nat.even_or_odd N with hN' | hN'
  · rw [hN'.neg_one_pow]
    exact (mul_pos (by norm_num : (0:ℝ) < 9/100) M₀).trans_le (rightBeta_even_mass hN ha ha₂ hr hc)
  · rw [hN'.neg_one_pow]
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 9/100) (sub_pos.mpr ha)) M₀).trans_le
      (rightBeta_odd_mass hN ha ha₂ hr hc)

theorem negative_probe_sign_rightBeta {N j : ℕ} (hN : 400 ≤ N) (hj : cut N < j) (hjN : j ≤ N)
    {a : ℝ} (ha : 1 < a) (hc : clock a (probe N a ha j) ∈ Icc (0:ℝ) 1) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j)) := by
  let r := probe N a ha j
  let h := clock a r
  let z := leftBetaRay (-h) 1
  let F := rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N (frequency (-h) 0) z
  let S := rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N
    ((a:ℂ)*frequency (-clock a⁻¹ r) 0) (if a ≤ 2 then z else I)
  let C := (1+r)^(2*N+1)*(a/(a-1))^N*(2*Real.pi*Real.exp (betaConstantLog a))
  have rp : 0 < r := probe_pos N j ha
  have ap : 0 < a := zero_lt_one.trans ha
  have hp : shape N*z.arg = (j:ℝ)*Real.pi := by
    unfold z h r
    rw [leftBetaRay_unit_arg]
    exact phase_probe_integer hj hjN ha
  have E : Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) = -C*(F+(-1:ℂ)^N*S).re :=
    pencil_eq_rightBeta_rotated (by omega : 2 ≤ N) ha rp hc
  have Cp : 0 < C := by unfold C; have h := sub_pos.mpr ha; positivity
  have p : 0 < (-1:ℝ)^j*(F+(-1:ℂ)^N*S).re := by
    by_cases H : a ≤ 2
    · unfold S
      rw [ite_eq_left H]
      exact rightBeta_coupled_projection hN ha H rp hc hp
    · unfold S
      rw [ite_eq_right H]
      exact rightBeta_fast_minus_slow_projection hN (lt_of_not_ge H) rp hc hp
  have y : (Real.pi*r)*((-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r)) =
      C*((-1:ℝ)^j*(F+(-1:ℂ)^N*S).re) := by
    rw [pow_succ,mul_neg_one]
    linear_combination (-((-1:ℝ)^j))*E
  exact (mul_pos_iff_of_pos_left (mul_pos Real.pi_pos rp)).mp (y.symm ▸ mul_pos Cp p)

end GLZ.WaveNodes
