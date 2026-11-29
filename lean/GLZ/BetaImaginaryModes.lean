module

public import GLZ.BetaBoundary
public import GLZ.BetaModeSymmetry
public import GLZ.LaplaceRayNormSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! The odd Fourier modes rotate to the imaginary axis and sum to a
single integrable kernel with the hyperbolic-sine denominator. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson

noncomputable def oddDamping (t : ℝ) : ℝ :=
  Real.exp (-Real.pi*t)/(1-Real.exp (-2*Real.pi*t))

noncomputable def imaginaryBetaMode (N : ℕ) (b r t : ℝ) : ℂ :=
  ((t:ℂ)^N*Complex.exp (I*((clock b r*t:ℝ):ℂ))*
    closedCenteredCoeff b r (I*(t:ℂ)))*(oddDamping t:ℂ)

theorem oddDamping_sinh {t : ℝ} (ht : 0 < t) :
    oddDamping t = (2*Real.sinh (Real.pi*t))⁻¹ := by
  let x := Real.pi*t
  have A : 0 < x := mul_pos Real.pi_pos ht
  have B : 0 < Real.sinh x := Real.sinh_pos_iff.mpr A
  have E : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have Q : Real.exp (-2*Real.pi*t) = Real.exp (-x)*Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    unfold x
    ring
  unfold oddDamping
  rw [show -Real.pi*t = -x by unfold x; ring,Q]
  have D : 0 < 1-Real.exp (-x)*Real.exp (-x) := by
    rw [← Q]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [A] : -2*Real.pi*t < 0))
  rw [← one_div]
  apply (div_eq_div_iff D.ne' (show (2*Real.sinh x) ≠ 0 by positivity)).2
  rw [Real.sinh_eq]
  linear_combination E

private noncomputable def negativeModeRate (b r : ℝ) (k : ℕ) : ℂ :=
  frequency (-clock b r) ((-((k:ℤ)):ℤ):ℝ)

private noncomputable def oddRate (k : ℕ) : ℝ := (2*(k:ℝ)+1)*Real.pi

private theorem negativeModeRate_mul_I (b r : ℝ) (k : ℕ) :
    negativeModeRate b r k*I = (oddRate k:ℂ)-I*(clock b r:ℂ) := by
  unfold negativeModeRate frequency oddRate
  push_cast
  ring_nf
  rw [I_sq]
  ring

private theorem oddRate_pos (k : ℕ) : 0 < oddRate k := by
  unfold oddRate
  positivity

private theorem rotate_centered_mode_to_I {b r : ℝ} (hb : 0 < b) (hc : clock b r < 0)
    (N k : ℕ) :
    centeredFourierMode N b r (-(k:ℤ)) =
      rotatedLaplace (closedCenteredCoeff b r) N (negativeModeRate b r k) I := by
  let w := negativeModeRate b r k
  have wp : 0 < w.re := by
    unfold w negativeModeRate frequency
    simpa only [add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,
      neg_re] using neg_pos.mpr hc
  have wp' : 0 < (w*1).re := by simpa only [mul_one] using wp
  have ip : 0 < (w*I).re := by
    change 0 < (negativeModeRate b r k*I).re
    rw [negativeModeRate_mul_I]
    simpa only [sub_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero]
      using oddRate_pos k
  rw [rotatedLaplace_eq (closedCenteredCoeff_differentiableAt hb r) (norm_closedCenteredCoeff_le hb r)
    N wp (by simp : 0 ≤ I.re) ip]
  rw [centeredFourierMode_rotated hb hc N (-(k:ℤ)) (s := 1) (by simp) wp']
  unfold rotatedLaplace rotatedIntegrand
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  simp only [w,negativeModeRate,one_mul,mul_one,
    closedCenteredCoeff_eq hb (by simpa only [ofReal_re] using ht : 0 < (t:ℂ).re)]

theorem imaginaryBetaMode_representation {b r : ℝ} (hb : 0 < b) (hc : clock b r < 0)
    (hg : |betaParameter b r| ≤ 1) {N : ℕ} (hN : 0 < N) :
    IntegrableOn (imaginaryBetaMode N b r) (Ioi 0) ∧
      (∑' k : ℤ, centeredFourierMode N b r k).re =
        2*(I^(N+1)*(∫ t in Ioi (0:ℝ), imaginaryBetaMode N b r t)).re := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f (k : ℕ) := rotatedIntegrand (closedCenteredCoeff b r) N (negativeModeRate b r k) I
  let g (k : ℕ) := rotatedIntegrand (fun _ => (1:ℂ)) N (oddRate k:ℂ) 1
  let C := Real.exp (betaGammaBound b)*Real.pi
  have cp : 0 ≤ C := by unfold C; positivity
  have fw (k : ℕ) : 0 < (negativeModeRate b r k*I).re := by
    rw [negativeModeRate_mul_I]
    simpa only [sub_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero]
      using oddRate_pos k
  have fi (k : ℕ) : Integrable (f k) μ := rotatedIntegrand_integrable
    (closedCenteredCoeff_differentiableAt hb r) (norm_closedCenteredCoeff_le hb r)
    N (by simp : 0 ≤ I.re) I_ne_zero (fw k)
  have rate (k : ℕ) : Real.pi*((k:ℝ)+1) ≤ ((oddRate k:ℂ)*1).re := by
    rw [mul_one,ofReal_re]
    unfold oddRate
    have p := mul_nonneg (show 0 ≤ (k:ℝ) by positivity) Real.pi_pos.le
    nlinarith only [p]
  obtain ⟨gi,gs⟩ : (∀ k, Integrable (g k) μ) ∧ Summable (fun k => ∫ t, ‖g k t‖ ∂μ) :=
    rotatedIntegrand_norm_series (f := fun _ => (1:ℂ)) (fun _ => differentiableAt_const _)
      (by intro; simp) zero_le_one hN (by simp : 0 < (1:ℂ).re) Real.pi_pos _ rate
  have gf (k : ℕ) (t : ℝ) (ht : 0 < t) : ‖f k t‖ ≤ C*‖g k t‖ := by
    have h : (I*(t:ℂ)).re = 0 := by simp [mul_re]
    have H := norm_closedCenteredCoeff_le hb r h.ge (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne'))
    unfold f g rotatedIntegrand
    simp only [negativeModeRate_mul_I,norm_mul,norm_exp,mul_one,one_mul,norm_one,neg_re,sub_re,
      mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero]
    convert mul_le_mul_of_nonneg_left H
      (mul_nonneg (norm_nonneg ((t:ℂ)^N)) (Real.exp_pos (-(oddRate k)*t)).le) using 1 <;> ring
  have fs : Summable (fun k => ∫ t, ‖f k t‖ ∂μ) := (gs.mul_left C).of_norm_bounded (fun k => by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),← integral_const_mul]
    apply integral_mono_ae (fi k).norm ((gi k).norm.const_mul C)
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
    exact gf k t ht)
  have sum_at (t : ℝ) (ht : 0 < t) : (∑' k, f k t) = imaginaryBetaMode N b r t := by
    let v := Real.exp (-2*Real.pi*t)
    let K := (t:ℂ)^N*Complex.exp (I*((clock b r*t:ℝ):ℂ))*closedCenteredCoeff b r (I*(t:ℂ))
    have v₀ : 0 < v := Real.exp_pos _
    have v₁ : v < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [mul_pos Real.pi_pos ht])
    have e (k : ℕ) : f k t = (K*(Real.exp (-Real.pi*t):ℂ))*((v:ℂ)^k) := by
      unfold f rotatedIntegrand
      rw [negativeModeRate_mul_I]
      have e₁ : -((oddRate k:ℂ)-I*(clock b r:ℂ))*(t:ℂ) =
          I*((clock b r*t:ℝ):ℂ)+((-Real.pi*t:ℝ):ℂ)+(k:ℂ)*((-2*Real.pi*t:ℝ):ℂ) := by
        unfold oddRate
        push_cast
        ring
      rw [e₁,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,← ofReal_exp,← ofReal_exp]
      unfold K v
      ring
    have vn : ‖(v:ℂ)‖ < 1 := by
      rw [norm_real,Real.norm_of_nonneg v₀.le]
      exact v₁
    simp only [e,tsum_mul_left,tsum_geometric_of_norm_lt_one vn,imaginaryBetaMode,oddDamping]
    change K*(Real.exp (-Real.pi*t):ℂ)*(1-(v:ℂ))⁻¹ =
      K*((Real.exp (-Real.pi*t)/(1-v):ℝ):ℂ)
    rw [ofReal_div,ofReal_sub,ofReal_one,div_eq_mul_inv,mul_assoc]
  have AE : (fun t => ∑' k, f k t) =ᵐ[μ] imaginaryBetaMode N b r := by
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht using sum_at t ht
  refine ⟨(integrable_tsum_of_integral_norm_series fi fs).congr AE,?_⟩
  rw [real_sum_centeredFourierMode hb hc hg hN]
  simp only [rotate_centered_mode_to_I hb hc,rotatedLaplace]
  change 2*(∑' k, I^(N+1)*(∫ t, f k t ∂μ)).re = _
  rw [tsum_mul_left,integral_tsum_of_summable_integral_norm fi fs,integral_congr_ae AE]

end GLZ.WaveNodes
