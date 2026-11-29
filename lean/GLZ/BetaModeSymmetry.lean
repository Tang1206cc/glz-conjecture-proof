module

public import GLZ.BetaRotatedModes
public import GLZ.BetaDensityLaplace
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Conjugate modes on the full Fourier lattice give twice the real
projection of the modes that are rotated to the common upper ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex MeasureTheory Set GLZ.Binet GLZ.NegativeClock GLZ.AlternatingPoisson
open scoped ComplexConjugate

private theorem conjugate_moment (j : ℕ) (s : ℂ) : moment j (conj s) = conj (moment j s) := by
  unfold moment
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [integrand,← Complex.exp_conj]

private theorem centeredBeta_conjugate {g : ℝ} (hg : |g| ≤ 1) {u : ℂ} (hu : 0 ≤ u.re) :
    centeredBeta g (conj u) = conj (centeredBeta g u) := by
  rw [(centeredBeta_density hg (by simpa only [conj_re] using hu : 0 ≤ (conj u).re)).2,
    (centeredBeta_density hg hu).2,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [map_mul,conj_ofReal,map_neg,← Complex.exp_conj]

private theorem centeredCoeff_conjugate {b r : ℝ} (hb : 0 < b)
    (hg : |betaParameter b r| ≤ 1) {z : ℂ} (hz : 0 ≤ z.re) :
    centeredCoeff b r (conj z) = conj (centeredCoeff b r z) := by
  have h : 0 ≤ (((b:ℂ)+1)*z).re := by
    simpa only [← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_nonneg (by positivity : 0 ≤ b+1) hz
  unfold centeredCoeff betaGammaLog
  simp only [map_mul,← Complex.exp_conj,map_sub,map_add,conj_ofReal,map_one,
    ← conjugate_moment,map_ofNat,← centeredBeta_conjugate hg h]

private theorem mode_of_real_integral {b r : ℝ} (hb : 0 < b) (hc : clock b r < 0)
    (N : ℕ) (k : ℤ) :
    centeredFourierMode N b r k = ∫ t in Ioi (0:ℝ),
      (t:ℂ)^N*Complex.exp (-(frequency (-clock b r) (k:ℝ))*(t:ℂ))*centeredCoeff b r (t:ℂ) := by
  have h := centeredFourierMode_rotated hb hc N k (s := 1) (by simp)
    (by simpa only [mul_one,frequency,add_re,mul_re,ofReal_re,ofReal_im,I_re,zero_mul,mul_zero,sub_zero,add_zero]
      using neg_pos.mpr hc)
  simpa only [rotatedLaplace,rotatedIntegrand,one_pow,one_mul,mul_one] using h

theorem centeredFourierMode_conjugate {b r : ℝ}
    (hb : 0 < b) (hc : clock b r < 0) (hg : |betaParameter b r| ≤ 1) (N : ℕ) (k : ℤ) :
    centeredFourierMode N b r (1-k) = conj (centeredFourierMode N b r k) := by
  rw [mode_of_real_integral hb hc,mode_of_real_integral hb hc,← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  have f : frequency (-clock b r) ((1-k:ℤ):ℝ) =
      conj (frequency (-clock b r) (k:ℝ)) := by
    unfold frequency
    simp only [map_add,map_mul,conj_ofReal,conj_I,Int.cast_sub,Int.cast_one]
    push_cast
    ring
  have c := centeredCoeff_conjugate hb hg (by simpa only [ofReal_re] using ht.le : 0 ≤ (t:ℂ).re)
  rw [conj_ofReal] at c
  rw [f]
  simp only [map_mul,map_pow,map_neg,conj_ofReal,← Complex.exp_conj,← c]

private theorem sum_nonpositive_modes {f : ℤ → ℂ} (hf : Summable f)
    (h : ∀ k, f (1-k) = conj (f k)) :
    (∑' k : ℤ, f k).re = 2*(∑' j : ℕ, f (-(j:ℤ))).re := by
  let g (k : ℤ) := f (-k)
  let neg := Equiv.neg ℤ
  have hg : Summable g := neg.summable_iff.mpr hf
  have hpos : Summable (fun j : ℕ => g (j:ℤ)) := hg.comp_injective (Nat.cast_injective (R := ℤ))
  have S : (∑' k : ℤ, f k) = (∑' j : ℕ, g (j:ℤ))+conj (∑' j : ℕ, g (j:ℤ)) := by
    calc
      _ = ∑' k : ℤ, g k := (neg.tsum_eq f).symm
      _ = ∑' j : ℕ, (g (j:ℤ)+g (-((j:ℤ)+1))) := (tsum_nat_add_neg_add_one hg).symm
      _ = ∑' j : ℕ, (g (j:ℤ)+conj (g (j:ℤ))) := by
        apply tsum_congr
        intro j
        have e : -(-((j:ℤ)+1)) = 1-(-(j:ℤ)) := by ring
        simp only [g,e,h]
      _ = _ := by rw [hpos.tsum_add (summable_conj.mpr hpos),conj_tsum]
  rw [S,add_re,conj_re]
  unfold g
  ring

theorem real_sum_centeredFourierMode {b r : ℝ} (hb : 0 < b) (hc : clock b r < 0)
    (hg : |betaParameter b r| ≤ 1) {N : ℕ} (hN : 0 < N) :
    (∑' k : ℤ, centeredFourierMode N b r k).re =
      2*(∑' j : ℕ, centeredFourierMode N b r (-(j:ℤ))).re :=
  sum_nonpositive_modes (centeredFourierMode_summable hb hc hN)
    (centeredFourierMode_conjugate hb hc hg N)

end GLZ.WaveNodes
