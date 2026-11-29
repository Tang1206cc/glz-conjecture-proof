module

public import GLZ.BarnesBetaBridge
public import GLZ.BetaImaginaryContinuation
public import GLZ.GammaRadialTail

/-! The physical Beta wave integrals have an equivalent Barnes
normalization on the imaginary ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory GLZ.NegativeClock

theorem imaginaryBetaMode_integrable {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    IntegrableOn (imaginaryBetaMode N a r) (Ioi 0) := by
  let C := Real.exp (betaGammaBound a)*Real.pi
  let ρ := Real.pi/2
  let G (t : ℝ) := C*(t^N*Real.exp (-ρ*t)+t^(N-1)*Real.exp (-ρ*t))
  have cp : 0 ≤ C := by unfold C; positivity
  have rp : 0 < ρ := Real.pi_div_two_pos
  have iG : IntegrableOn G (Ioi 0) := by
    have e (n : ℕ) : IntegrableOn (fun t : ℝ => t^n*Real.exp (-ρ*t)) (Ioi 0) := by
      have h := GLZ.GammaExpectation.gammaRadialWeight_integrable
        (show 0 < (n:ℝ)+1 by positivity) rp
      change IntegrableOn (fun t : ℝ => t^((n:ℝ)+1-1)*Real.exp (-ρ*t)) (Ioi 0) at h
      simpa only [add_sub_cancel_right,Real.rpow_natCast] using h
    exact ((e N).add (e (N-1))).const_mul C
  have w₀ {t : ℝ} : (I*(t:ℂ)).re = 0 :=
    by simp only [mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero]
  have wn {t : ℝ} (ht : 0 < t) : I*(t:ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne')
  have S : ContinuousOn (imaginaryBetaMode N a r) (Ioi 0) := by
    intro t (ht : 0 < t)
    have A : ContinuousAt (fun v : ℝ => (v:ℂ)^N*Complex.exp (I*((clock a r*v:ℝ):ℂ))) t := by fun_prop
    have B : ContinuousAt (fun v : ℝ => closedCenteredCoeff a r (I*(v:ℂ))) t := by
      have c : ContinuousAt (fun v : ℝ => I*(v:ℂ)) t := by fun_prop
      have d : ContinuousAt (closedCenteredCoeff a r) (I*(t:ℂ)) :=
        (closedCenteredCoeff_differentiableAt ha r w₀.ge (wn ht)).continuousAt
      exact ContinuousAt.comp (f := fun v : ℝ => I*(v:ℂ)) d c
    have Z : ContinuousAt (fun v : ℝ => (oddDamping v:ℂ)) t := by
      have h : 0 < 2*Real.pi*t := by positivity
      have n : 1-Real.exp (-2*Real.pi*t) ≠ 0 := (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by linarith only [h]))).ne'
      unfold oddDamping
      exact continuous_ofReal.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop) n)
    exact ((A.mul B).mul Z).continuousWithinAt
  apply iG.mono' (S.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨d₀,d₁⟩ := oddDamping_majorant ht
  have dp : oddDamping t ≤ (1+t⁻¹)*Real.exp (-ρ*t) :=
    (le_mul_of_one_le_right d₀ (Real.one_le_exp_iff.mpr (mul_nonneg rp.le ht.le))).trans d₁
  have c := norm_closedCenteredCoeff_le ha r w₀.ge (wn ht)
  have i : ‖Complex.exp (I*((clock a r*t:ℝ):ℂ))‖ = 1 := by
    simp only [norm_exp,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero]
  have h : t^N*t⁻¹ = t^(N-1) := by
    nth_rw 1 [show N = (N-1)+1 by omega]
    rw [pow_succ,mul_assoc,mul_inv_cancel₀ ht.ne',mul_one]
  have T₀ : 0 ≤ t^N := pow_nonneg ht.le _
  unfold imaginaryBetaMode
  rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le,i,mul_one,
    norm_real,Real.norm_of_nonneg d₀]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left c T₀) dp d₀ (mul_nonneg T₀ cp)).trans_eq ?_
  unfold G
  rw [← h]
  ring

noncomputable def barnesImaginaryDensity (N : ℕ) (a r t : ℝ) : ℂ :=
  I*(I*(t:ℂ))^N*barnesRawWave a (Real.sqrt (a*r)) (I*(t:ℂ))

theorem barnesImaginaryDensity_eq {N : ℕ} {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    barnesImaginaryDensity N a r t =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*I^N*imaginaryBetaMode N a r t := by
  let s := I*(t:ℂ)
  have re : s.re = 0 := by unfold s; simp only [mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero]
  have im : s.im = t := by unfold s; simp only [mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add]
  have si : s.im ≠ 0 := im.symm ▸ ht.ne'
  have p := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have sn : Complex.sin ((Real.pi:ℂ)*s) = I*(Real.sinh (Real.pi*t):ℂ) := by
    rw [show (Real.pi:ℂ)*s = ((Real.pi*t:ℝ):ℂ)*I by unfold s; push_cast; ring,
      Complex.sin_mul_I,← ofReal_sinh]
    ring
  have ce : Complex.exp ((clock a r:ℂ)*s+(betaConstantLog a:ℂ)) =
      (Real.exp (betaConstantLog a):ℂ)*Complex.exp (I*((clock a r*t:ℝ):ℂ)) := by
    rw [Complex.exp_add,ofReal_exp,show (clock a r:ℂ)*s = I*((clock a r*t:ℝ):ℂ) by unfold s; push_cast; ring]
    ring
  change I*s^N*barnesRawWave a (Real.sqrt (a*r)) s = _
  rw [barnesRawWave_eq_closedCenteredCoeff ha hr re si,sn,ce,imaginaryBetaMode,oddDamping_sinh ht]
  unfold s
  rw [mul_pow]
  push_cast
  field_simp [I_ne_zero,ofReal_ne_zero.mpr p.ne'] <;> ring

theorem barnesImaginaryDensity_integrable {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) : IntegrableOn (barnesImaginaryDensity N a r) (Ioi 0) := by
  apply ((imaginaryBetaMode_integrable hN ha r).const_mul
    (((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*I^N)).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact (barnesImaginaryDensity_eq ha hr ht).symm

noncomputable def barnesImaginaryIntegral (N : ℕ) (a r : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ), barnesImaginaryDensity N a r t

theorem barnesImaginaryIntegral_eq {N : ℕ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    barnesImaginaryIntegral N a r =
      ((2*Real.pi*Real.exp (betaConstantLog a):ℝ):ℂ)*I^N*imaginaryBetaIntegral N a (r:ℂ) := by
  rw [imaginaryBetaIntegral_ofReal N ha hr,barnesImaginaryIntegral,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact barnesImaginaryDensity_eq ha hr ht

theorem pencil_eq_barnes_imaginary {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 1 < a) (hr : 0 < r) :
    let v := a/(a-1)
    let u := -(1/(a-1))
    Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) =
      (1+r)^(2*N+1)*(((v:ℂ)^N* barnesImaginaryIntegral N a r+
        (u:ℂ)^N*barnesImaginaryIntegral N a⁻¹ r).im) := by
  let v := a/(a-1)
  let u := -(1/(a-1))
  let C : ℂ := (centeredSpeed N a v:ℂ)*imaginaryBetaIntegral N a (r:ℂ)+
    (centeredSpeed N a⁻¹ u:ℂ)*imaginaryBetaIntegral N a⁻¹ (r:ℂ)
  have ap := zero_lt_one.trans ha
  have bp := inv_pos.mpr ap
  have H := pencil_two_imaginary_waves hN ha hr
  change (1+r)^(2*N+1)*2*(I^(N+1)*C).re = -r*(pencil N (a/(a-1)^2)).eval (-r) at H
  have E : (v:ℂ)^N*barnesImaginaryIntegral N a r+(u:ℂ)^N*barnesImaginaryIntegral N a⁻¹ r =
      ((2*Real.pi:ℝ):ℂ)*(I^N*C) := by
    rw [barnesImaginaryIntegral_eq ap hr,barnesImaginaryIntegral_eq bp hr]
    unfold C centeredSpeed
    simp only [ofReal_mul,ofReal_pow,ofReal_ofNat]
    ring
  have K : (I^(N+1)*C).re = -(I^N*C).im := by
    rw [show I^(N+1)*C = I*(I^N*C) by rw [pow_succ]; ring,Complex.I_mul_re]
  rw [K] at H
  change _ = (1+r)^(2*N+1)*(((v:ℂ)^N*barnesImaginaryIntegral N a r+
    (u:ℂ)^N*barnesImaginaryIntegral N a⁻¹ r).im)
  rw [E,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  linear_combination Real.pi*H

end GLZ.WaveNodes
