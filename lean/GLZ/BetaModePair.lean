module

public import GLZ.BetaLeftRay
public import GLZ.BetaRotatedModes

/-! The two odd-frequency modes share a radial variable. Their
relative phase is the exact difference of the two clocks. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.Binet GLZ.AlternatingPoisson GLZ.NegativeClock

theorem centeredCoeff_fast_factor (a r : ℝ) (s : ℂ) :
    centeredCoeff a r s = Complex.exp (betaBranchLog a s)*commonBetaFactor a r s := by
  unfold centeredCoeff betaGammaLog betaBranchLog commonBetaFactor
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem centeredCoeff_slow_factor {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (s : ℂ) :
    centeredCoeff a⁻¹ r ((a:ℂ)*s) = Complex.exp (-(betaBranchLog a s))*commonBetaFactor a r s := by
  let u := ((a:ℂ)+1)*s
  have e : (((a⁻¹:ℝ):ℂ)+1)*((a:ℂ)*s) = u := by
    have p : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    unfold u
    rw [ofReal_inv]
    field_simp [p] <;> ring
  have n : (((a⁻¹:ℝ):ℂ))*((a:ℂ)*s) = s := by
    rw [ofReal_inv,← mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr ha.ne'),one_mul]
  unfold centeredCoeff betaGammaLog betaBranchLog commonBetaFactor
  rw [betaParameter_reciprocal ha hr,e,n,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold u
  ring

theorem leftBetaRay_mul_real (H t : ℝ) :
    leftBetaRay H 1*(t:ℂ) = leftBetaRay H t := by
  unfold leftBetaRay
  push_cast
  ring

theorem leftBetaRay_carrier (H : ℝ) :
    frequency H 0*leftBetaRay H 1 = (betaClockNorm H:ℂ) := by
  let ρ := betaClockNorm H
  have p : 0 < ρ := betaClockNorm_pos H
  have E : (H^2+Real.pi^2)/ρ = ρ := by
    apply (div_eq_iff p.ne').mpr
    rw [← pow_two,betaClockNorm_sq]
  apply Complex.ext
  · rw [mul_re,(leftBetaRay_parts H 1).1,(leftBetaRay_parts H 1).2,ofReal_re]
    simp only [frequency,zero_mul,zero_sub,neg_mul,ofReal_neg,mul_re,mul_im,add_re,add_im,
      ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one,neg_zero]
    change H*(H/ρ)-(Real.pi*(-1))*(Real.pi/ρ) = ρ
    calc
      _ = (H^2+Real.pi^2)/ρ := by ring
      _ = ρ := E
  · rw [mul_im,(leftBetaRay_parts H 1).1,(leftBetaRay_parts H 1).2,ofReal_im]
    simp only [frequency,zero_mul,zero_sub,neg_mul,ofReal_neg,mul_re,mul_im,add_re,add_im,
      ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one,neg_zero]
    ring

theorem leftBetaRay_mode_factor (H t : ℝ) (k : ℕ) :
    frequency H ((-((k:ℤ)):ℤ):ℝ)*leftBetaRay H t =
      ((betaClockNorm H*t:ℝ):ℂ)-((2*(k:ℝ)*Real.pi:ℝ):ℂ)*I*leftBetaRay H t := by
  have E : frequency H ((-((k:ℤ)):ℤ):ℝ) =
      frequency H 0-((2*(k:ℝ)*Real.pi:ℝ):ℂ)*I := by
    unfold frequency
    push_cast
    ring
  rw [E,sub_mul]
  have h : frequency H 0*leftBetaRay H t = ((betaClockNorm H*t:ℝ):ℂ) := by
    rw [← leftBetaRay_mul_real,← mul_assoc,leftBetaRay_carrier,ofReal_mul]
  rw [h]

theorem leftBetaRay_slow_frequency (a r : ℝ) (s : ℂ) (k : ℕ) :
    frequency (-clock a⁻¹ r) ((-((k:ℤ)):ℤ):ℝ)*((a:ℂ)*s) =
      frequency (-clock a r) ((-((k:ℤ)):ℤ):ℝ)*s+
        leftBetaFrequency a (clock a r-a*clock a⁻¹ r) k s := by
  unfold frequency leftBetaFrequency
  push_cast
  ring

theorem centerBeta_pair_prefactors {a : ℝ} (ha : 0 < a) (N : ℕ) (s : ℂ) :
    (((-(1/(a-1)):ℝ):ℂ)^N*Complex.exp (betaConstantLog a⁻¹:ℂ))*((a:ℂ)*s)^(N+1) =
      ((-1:ℂ)^N)*((((a/(a-1):ℝ):ℂ)^N*Complex.exp (betaConstantLog a:ℂ))*s^(N+1)) := by
  have ap : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h : betaConstantLog a⁻¹ = betaConstantLog a-Real.log a := by
    unfold betaConstantLog
    rw [Real.log_inv]
    ring
  have L : Complex.exp (Real.log a:ℂ) = (a:ℂ) := by rw [← ofReal_exp,Real.exp_log ha]
  rw [h,ofReal_sub,Complex.exp_sub,L,ofReal_neg,
    neg_pow,mul_pow,pow_succ (a:ℂ),show (↑(a/(a-1):ℝ):ℂ) =
      (a:ℂ)*((1/(a-1):ℝ):ℂ) by rw [← ofReal_mul]; ring,mul_pow]
  field_simp [ap] <;> ring

end GLZ.WaveNodes
