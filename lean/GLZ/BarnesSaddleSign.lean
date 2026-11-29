module

public import GLZ.BarnesMainProjection
public import GLZ.BarnesSlowMass
public import GLZ.NegativeProbeRadiusBound

/-! The Barnes projection and the slower correction at an integer
clock probe have a strict gap. The exact half-order phase fixes its sign. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation GLZ.AlternatingPoisson

theorem halfPowerCarrier_at_reflected_integer {N j : ℕ} {h : ℝ} (hp : 0 < h)
    (H : shape N*((( -h:ℝ):ℂ)+(Real.pi:ℂ)*I).arg = (j:ℝ)*Real.pi) :
    halfPowerCarrier N (leftBetaRay h 1) = I*(-1:ℂ)^N*(-1:ℂ)^j := by
  let z := leftBetaRay h 1
  rw [barnes_phase_reflection hp,mul_sub] at H
  have e : z.arg = Real.arctan (Real.pi/h) := arg_leftBetaRay hp (by norm_num)
  have p : shape N*z.arg = (N:ℝ)*Real.pi+Real.pi/2-(j:ℝ)*Real.pi := by
    rw [e]
    unfold shape at *
    nlinarith only [H]
  change halfPowerCarrier N z = _
  rw [halfPowerCarrier,p]
  have E : I*(((N:ℝ)*Real.pi+Real.pi/2-(j:ℝ)*Real.pi:ℝ):ℂ) =
      (((Real.pi/2:ℝ):ℂ)*I+(N:ℂ)*((Real.pi:ℂ)*I))-(j:ℂ)*((Real.pi:ℂ)*I) := by
    push_cast
    ring
  rw [E,Complex.exp_sub,Complex.exp_add,ofReal_div,ofReal_ofNat,Complex.exp_pi_div_two_mul_I,
    Complex.exp_nat_mul,Complex.exp_nat_mul]
  simp only [Complex.exp_pi_mul_I]
  rcases Nat.even_or_odd j with hj | hj <;> simp [hj.neg_one_pow,div_eq_mul_inv,inv_neg]

theorem signed_barnes_im (N j : ℕ) (C : ℝ) (J : ℂ) :
    (-1:ℝ)^j*((-1:ℝ)^N*(((C:ℂ)*(I*(-1:ℂ)^N*(-1:ℂ)^j))*J).im) = C*J.re := by
  rcases Nat.even_or_odd N with hN | hN <;> rcases Nat.even_or_odd j with hj | hj <;>
    simp [hN.neg_one_pow,hj.neg_one_pow,mul_im,mul_re]

theorem negative_probe_sign_barnes {N j : ℕ} (hN : 400 ≤ N) (hj : cut N < j) (hjN : j ≤ N)
    {a : ℝ} (ha : 1 < a) (hh : 1 ≤ clock a (probe N a ha j)) (hr₂ : probe N a ha j ≤ a/2) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j)) := by
  let r := probe N a ha j
  let h := clock a r
  let ρ := betaClockNorm h
  let m := shape N
  let z := leftBetaRay h 1
  let F := rotatedLaplace (barnesSaddleAmplitude a r) N (frequency h 0) z
  let S := ∫ t in Ioi (0:ℝ), barnesSlowCorrectionDensity N a r t
  let J := ∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*barnesMainRadialAmplitude a r t
  let C := barnesMainRadialConstant a r
  let D := (1+r)^(2*N+1)*(a/(a-1))^N
  let M := gammaRadialMass m ρ
  have rp : 0 < r := probe_pos N j ha
  have hp : 0 < h := zero_lt_one.trans_le hh
  have ap := zero_lt_one.trans ha
  have r₀ : ρ = ‖((-h:ℝ):ℂ)+(Real.pi:ℂ)*I‖ := by
    unfold ρ betaClockNorm
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [add_re,mul_re,mul_im,add_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,zero_add,
      add_zero,sub_zero]
    congr 1
    ring
  have hρ : ρ ≤ (201/100)*m := by
    rw [r₀]
    exact negativeProbe_norm_le hN hj hjN ha
  have Cp : 0 < C := barnesMainRadialConstant_pos ap rp
  have Mp : 0 < M := gammaRadialMass_pos (by unfold m shape; positivity) (betaClockNorm_pos _)
  have Dp : 0 < D := by unfold D; have b := sub_pos.mpr ha; positivity
  have H : halfPowerCarrier N z = I*(-1:ℂ)^N*(-1:ℂ)^j :=
    halfPowerCarrier_at_reflected_integer hp (phase_probe_integer hj hjN ha)
  have f : F = (C:ℂ)*halfPowerCarrier N z*J :=
    (barnesMain_radial (by omega : 2 ≤ N) ha rp hp).2
  have fc : (-1:ℝ)^j*((-1:ℝ)^N*F.im) = C*J.re := by
    rw [f,H,signed_barnes_im]
  have Fp : (1/100)*M ≤ J.re := barnes_main_mass hN ha rp hr₂ hh hρ
  have Sm : ‖S‖ ≤ (1/1000)*C*M := barnes_slow_correction_small hN ha rp hr₂ hh hρ
  have B : -((1/1000)*C*M) ≤ (-1:ℝ)^j*((-1:ℝ)^N*S.im) := by
    apply (abs_le.mp ?_).1
    rw [abs_mul,abs_neg_one_pow,one_mul,abs_mul,abs_neg_one_pow,one_mul]
    exact (abs_im_le_norm _).trans Sm
  have Q : 0 < (-1:ℝ)^j*((-1:ℝ)^N*(F+S).im) := by
    rw [add_im,mul_add,mul_add,fc]
    have v := mul_le_mul_of_nonneg_left Fp Cp.le
    nlinarith only [v,B,mul_pos Cp Mp]
  have E : Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) = -D*((-1:ℝ)^N*(F+S).im) := by
    rw [pencil_eq_barnes_raw_pair (by omega : 0 < N) ha rp,
      barnesRawPair_eq_core_ray ha rp hp (by omega : 2 ≤ N)]
    simp only [sub_im,neg_im,add_im]
    unfold D F S
    ring
  have y : (Real.pi*r)*((-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r)) =
      D*((-1:ℝ)^j*((-1:ℝ)^N*(F+S).im)) := by
    rw [pow_succ,mul_neg_one]
    linear_combination (-((-1:ℝ)^j))*E
  exact (mul_pos_iff_of_pos_left (mul_pos Real.pi_pos rp)).mp (y.symm ▸ mul_pos Dp Q)

end GLZ.WaveNodes
