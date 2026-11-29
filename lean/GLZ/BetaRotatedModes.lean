module

public import GLZ.BetaFourier
public import GLZ.LaplaceOpenRotation
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Each odd Fourier mode admits a common radial direction as long as
the exponential decays in that direction. The underlying exponent of
the unnormalized amplitude is the original integer order. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.AlternatingPoisson

theorem centeredCoeff_differentiableAt {b r : ℝ} (hb : 0 < b)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (centeredCoeff b r) z := by
  let f (w : ℂ) := Complex.exp (Complex.log w/2)
  have e : centeredCoeff b r = fun w => centeredWaveAmplitude b r w/f w := by
    funext w
    unfold centeredWaveAmplitude f
    rw [mul_comm]
    exact (mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)).symm
  have d := (centeredWaveAmplitude_differentiableOn hb r).differentiableAt
    ((isOpen_re_gt 0).mem_nhds hz)
  have L := (((Complex.differentiableAt_log (Or.inl hz : z ∈ Complex.slitPlane)).div_const
    (2:ℂ)).cexp)
  rw [e]
  exact d.div L (Complex.exp_ne_zero _)

private theorem normalized_kernel_integer_power (N : ℕ) (w : ℂ) {t : ℝ} (ht : 0 < t) :
    GammaLaplace.kernel (NegativeClock.shape N) w t*Complex.exp (Complex.log (t:ℂ)/2) =
      (t:ℂ)^N*Complex.exp (-w*(t:ℂ)) := by
  have E : ((NegativeClock.shape N:ℝ):ℂ)-1 =
      ((NegativeClock.shape N-1:ℝ):ℂ) := by push_cast; rfl
  have R : Complex.exp (Complex.log (t:ℂ)/2) = ((t^(1/2:ℝ):ℝ):ℂ) := by
    rw [← Complex.ofReal_log ht.le,← ofReal_ofNat,← ofReal_div,← ofReal_exp,
      show Real.log t/2 = Real.log t*(1/2) by ring,← Real.rpow_def_of_pos ht]
  rw [GammaLaplace.kernel,E,← ofReal_cpow ht.le,R,mul_right_comm,← ofReal_mul,
    ← Real.rpow_add ht]
  rw [show NegativeClock.shape N-1+1/2 = (N:ℝ) by unfold NegativeClock.shape; ring,
    Real.rpow_natCast,ofReal_pow]

theorem centeredFourierMode_rotated {b r : ℝ} (hb : 0 < b) (hc : NegativeClock.clock b r < 0)
    (N : ℕ) (k : ℤ) {s : ℂ} (hs : 0 < s.re)
    (hd : 0 < (frequency (-NegativeClock.clock b r) (k:ℝ)*s).re) :
    centeredFourierMode N b r k =
      rotatedLaplace (centeredCoeff b r) N (frequency (-NegativeClock.clock b r) (k:ℝ)) s := by
  let H := -NegativeClock.clock b r
  let W := frequency H (k:ℝ)
  let m := NegativeClock.shape N
  let ε := H/4
  let C := Real.exp (betaGammaBound b)*Real.pi*(1+ε⁻¹)
  have hp : 0 < H := neg_pos.mpr hc
  have ep : 0 < ε := div_pos hp (by norm_num)
  have wp : W.re = H := by simp [W,frequency,mul_re]
  have mp : 0 < m := by dsimp [m,NegativeClock.shape]; positivity
  have Cp : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le Real.pi_pos.le)
      (add_nonneg zero_le_one (inv_nonneg.mpr ep.le))
  have R := WeightedLaplace.integral_eq_scaled mp ep.le Cp
    (centeredWaveAmplitude_differentiableOn hb r)
    (fun z hz => norm_centeredWaveAmplitude_le hb r hz ep)
    (show ε < W.re by rw [wp]; unfold ε; linarith)
  change W⁻¹^(m:ℂ)*WeightedLaplace.scaled (centeredWaveAmplitude b r) m W = _
  rw [← R,rotatedLaplace_eq_open (centeredCoeff_differentiableAt (r := r) hb)
    (norm_centeredCoeff_le hb r) N (wp ▸ hp : 0 < W.re) hs hd]
  unfold WeightedLaplace.integral rotatedLaplace
  simp only [one_pow,one_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  unfold centeredWaveAmplitude rotatedIntegrand
  simp only [mul_one,one_mul,← mul_assoc]
  rw [normalized_kernel_integer_power N W ht]

theorem centeredFourierMode_summable {b r : ℝ} (hb : 0 < b) (hc : NegativeClock.clock b r < 0)
    {N : ℕ} (hN : 0 < N) :
    Summable (centeredFourierMode N b r) := by
  let H := -NegativeClock.clock b r
  let ε := H/4
  let C := Real.exp (betaGammaBound b)*Real.pi*(1+ε⁻¹)
  let m := NegativeClock.shape N
  have hp : 0 < H := neg_pos.mpr hc
  have ep : 0 < ε := div_pos hp (by norm_num)
  have mp : 1 < m := by
    dsimp [m,NegativeClock.shape]
    linarith only [(show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)]
  have Cp : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le Real.pi_pos.le)
      (add_nonneg zero_le_one (inv_nonneg.mpr ep.le))
  exact summable_scaled_modes (H := H) mp ep.le (by unfold ε; linarith)
    (by unfold ε; linarith) Cp (fun _ hz => norm_centeredWaveAmplitude_le hb r hz ep)

end GLZ.WaveNodes
