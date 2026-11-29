module

public import GLZ.BetaAmplitude

/-! Removing the exact clock leaves the same centered Beta factor for the
fast branch and the rescaled slow branch. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet GLZ.NegativeClock

noncomputable def betaPeak (g : ℝ) : ℝ :=
  let d := Real.sqrt (1+g^2)
  d-1+Real.log 2-Real.log (1+d)

noncomputable def centeredBeta (g : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (-(betaPeak g:ℂ)*u)*betaTransform g u

private theorem betaHeight_eq_peak {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    betaHeight b r = betaPeak (betaParameter b r) := by
  have eq : betaParameter b r ^ 2 = 4*b*r/(1+b)^2 := by
    rw [betaParameter,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hb.le hr)]
    ring
  simp only [betaHeight,betaPeak,eq]

theorem interpolatedAmplitude_centered_beta {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    interpolatedAmplitude b r s =
      Complex.exp ((clock b r:ℂ)*s+(betaConstantLog b:ℂ)+betaGammaLog b s)*
        centeredBeta (betaParameter b r) (((b:ℂ)+1)*s) := by
  rw [interpolatedAmplitude_beta hb hr hs,centeredBeta,← mul_assoc,← Complex.exp_add]
  congr 2
  rw [clock,correction_closed hb hr.le,betaHeight_eq_peak hb hr.le]
  push_cast
  ring

noncomputable def betaBranchLog (a : ℝ) (s : ℂ) : ℂ :=
  moment 0 ((a:ℂ)*s)-moment 0 s

noncomputable def commonBetaFactor (a r : ℝ) (s : ℂ) : ℂ :=
  let u := ((a:ℂ)+1)*s
  Complex.exp (moment 0 u-moment 0 (2*u))*centeredBeta (betaParameter a r) u

theorem interpolatedAmplitude_beta_fast {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    interpolatedAmplitude a r s =
      Complex.exp ((clock a r:ℂ)*s+(betaConstantLog a:ℂ)+betaBranchLog a s)*
        commonBetaFactor a r s := by
  rw [interpolatedAmplitude_centered_beta ha hr hs,commonBetaFactor,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold betaBranchLog betaGammaLog
  ring

/-- After scaling the slow argument by a, only the individual Gamma ratio
and the clock in the exponential change. -/
theorem interpolatedAmplitude_beta_slow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    interpolatedAmplitude a⁻¹ r ((a:ℂ)*s) =
      (a:ℂ)⁻¹*Complex.exp (((a*clock a⁻¹ r:ℝ):ℂ)*s+(betaConstantLog a:ℂ)-betaBranchLog a s)*
        commonBetaFactor a r s := by
  have ap : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have asp : 0 < ((a:ℂ)*s).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ha hs
  have U : (((a:ℂ)⁻¹)+1)*((a:ℂ)*s) = ((a:ℂ)+1)*s := by field_simp [ap]; ring
  have R : (a:ℂ)⁻¹*((a:ℂ)*s) = s := by rw [← mul_assoc,inv_mul_cancel₀ ap,one_mul]
  have B : betaConstantLog a⁻¹ = betaConstantLog a-Real.log a := by
    rw [betaConstantLog,betaConstantLog,Real.log_inv]
    ring
  have K : (a:ℂ)⁻¹ = Complex.exp ((-Real.log a:ℝ):ℂ) := by
    rw [← ofReal_inv,← ofReal_exp,Real.exp_neg,Real.exp_log ha]
  rw [interpolatedAmplitude_centered_beta (inv_pos.mpr ha) hr asp,commonBetaFactor,
    betaParameter_reciprocal ha hr.le,betaGammaLog,B,K]
  simp only [ofReal_inv,U,R,betaBranchLog,ofReal_sub,ofReal_mul,ofReal_neg]
  let u := ((a:ℂ)+1)*s
  let E := (a:ℂ)*(clock a⁻¹ r:ℂ)*s+(betaConstantLog a:ℂ)-(moment 0 ((a:ℂ)*s)-moment 0 s)
  let G := moment 0 u-moment 0 (2*u)
  let L := -(Real.log a:ℂ)
  let T := centeredBeta (betaParameter a r) u
  change _ = (Complex.exp L*Complex.exp E)*(Complex.exp G*T)
  calc
    _ = Complex.exp (L+E+G)*T := by congr 2; dsimp [L,E,G,u]; ring
    _ = _ := by rw [Complex.exp_add (L+E) G,Complex.exp_add L E]; ring

end GLZ.WaveNodes
