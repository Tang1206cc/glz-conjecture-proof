module

public import GLZ.WaveFourier
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The odd Fourier modes are paired by conjugation. The resulting
one-sided series is used for the first-mode sign comparison. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex MeasureTheory Set GLZ.Binet GLZ.AlternatingPoisson
open scoped ComplexConjugate

private theorem moment_conj (n : ℕ) (z : ℂ) :
    moment n (conj z) = conj (moment n z) := by
  unfold moment
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [integrand, ← Complex.exp_conj]

private theorem hyperFactor_conj (b r : ℝ) (z : ℂ) :
    hyperFactor b r (conj z) = conj (hyperFactor b r z) := by
  simp only [hyperFactor, regularized_zero_one_eq, map_mul, conj_tsum]
  congr 1
  · rw [← Gamma_conj]
    simp
  · apply tsum_congr
    intro n
    simp only [map_div₀, map_mul, map_pow, conj_ofReal, map_natCast, ← Gamma_conj, map_add, map_one]

theorem normalizedAmplitude_conj (b r : ℝ) (z : ℂ) :
    normalizedAmplitude b r (conj z) = conj (normalizedAmplitude b r z) := by
  simp only [normalizedAmplitude, hyperFactor_conj, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [logAmplitude, map_sub, ← moment_conj, map_mul, conj_ofReal, map_add, map_one]

private theorem kernel_one_conj (m : ℝ) {t : ℝ} (ht : 0 < t) :
    conj (GammaLaplace.kernel m 1 t) = GammaLaplace.kernel m 1 t := by
  have q : (t:ℂ)^((m:ℂ)-1) = ((t^(m-1):ℝ):ℂ) := by
    rw [ofReal_cpow ht.le]
    push_cast
    rfl
  simp only [GammaLaplace.kernel, neg_one_mul, q, ← ofReal_neg, ← ofReal_exp, map_mul, conj_ofReal]

private theorem scaled_conj (m b r : ℝ) (z : ℂ) :
    WeightedLaplace.scaled (normalizedAmplitude b r) m (conj z) =
      conj (WeightedLaplace.scaled (normalizedAmplitude b r) m z) := by
  unfold WeightedLaplace.scaled
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
  simp only [map_mul, kernel_one_conj m ht, ← normalizedAmplitude_conj, map_div₀, conj_ofReal]

private theorem reflected_frequency (H : ℝ) (k : ℤ) :
    frequency H ((1-k:ℤ):ℝ) = conj (frequency H (k:ℝ)) := by
  apply Complex.ext
  · simp [frequency, Complex.mul_re]
  · simp [frequency, Complex.mul_im]
    ring

theorem fourierMode_conj {N : ℕ} {b r : ℝ} (hH : 0 < logScale b r) (k : ℤ) :
    fourierMode N b r (1-k) = conj (fourierMode N b r k) := by
  dsimp only [fourierMode]
  rw [reflected_frequency, scaled_conj, map_mul, ← map_inv₀]
  let w := frequency (logScale b r) (k:ℝ)
  have p : 0 < w.re := by simpa [w, frequency] using hH
  have wn : w ≠ 0 := fun e => p.ne' (by rw [e, zero_re])
  have ip : 0 < w⁻¹.re := by rw [inv_re]; exact div_pos p (normSq_pos.mpr wn)
  have t : |arg (w⁻¹)| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl ip)
  have q : arg (w⁻¹) ≠ Real.pi := by
    intro h
    rw [h, abs_of_pos Real.pi_pos] at t
    linarith [Real.pi_pos]
  change (conj (w⁻¹))^(NegativeClock.shape N:ℂ)*_ = _
  rw [conj_cpow _ _ q, conj_ofReal]

theorem fourierMode_summable {N : ℕ} (hN : 0 < N) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hHalf : 2*r ≤ logScale b r) : Summable (fourierMode N b r) := by
  have hm : 1 < NegativeClock.shape N := by
    unfold NegativeClock.shape
    have np : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hh : r < logScale b r := by linarith
  exact summable_scaled_modes hm hr.le hh hHalf (Real.exp_pos _).le
    (fun _ h => normalizedAmplitude_bound hb hr.le h)

private theorem sum_conjugate_lattice {f : ℤ → ℂ} (h : Summable f)
    (pair : ∀ k, f (1-k) = conj (f k)) :
    (∑' k : ℤ, f k) = (∑' j : ℕ, f ((j:ℤ)+1))+conj (∑' j : ℕ, f ((j:ℤ)+1)) := by
  let e := Equiv.addRight (1:ℤ)
  let g (k : ℤ) := f (k+1)
  have hg : Summable g := (e.summable_iff).mpr h
  have pos : Summable (fun j : ℕ => g (j:ℤ)) := hg.comp_injective (Nat.cast_injective (R := ℤ))
  calc
    _ = ∑' k : ℤ, g k := (e.tsum_eq f).symm
    _ = ∑' j : ℕ, (g (j:ℤ)+g (-((j:ℤ)+1))) := (tsum_nat_add_neg_add_one hg).symm
    _ = ∑' j : ℕ, (g (j:ℤ)+conj (g (j:ℤ))) := by
      apply tsum_congr
      intro j
      have h : -((j:ℤ)+1)+1 = 1-((j:ℤ)+1) := by ring
      simp only [g, h, pair]
    _ = _ := by
      rw [pos.tsum_add (summable_conj.mpr pos), conj_tsum]

/-- Only positive odd frequencies are needed in the real projection. -/
theorem real_sum_fourierMode {N : ℕ} (hN : 0 < N) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hHalf : 2*r ≤ logScale b r) :
    (∑' k : ℤ, fourierMode N b r k).re =
      2*(∑' j : ℕ, fourierMode N b r ((j:ℤ)+1)).re := by
  rw [sum_conjugate_lattice (fourierMode_summable hN hb hr hHalf)
    (fourierMode_conj (by linarith : 0 < logScale b r)), add_re, conj_re]
  ring

end GLZ.WaveNodes
