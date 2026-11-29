module

public import GLZ.WaveGamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The regularized confluent hypergeometric factor as a Beta integral.
Using the square of the symmetric integration variable keeps the integrable
endpoint exponents explicit. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set MeasureTheory Complex
open scoped Topology

noncomputable def betaDensity (z : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^((1/2:ℂ)-1)*(1-(t:ℂ))^(z-1)

private theorem half_gamma_factorial (k : ℕ) :
    Gamma ((k:ℂ)+1/2)*(k.factorial:ℂ) =
      ((2*k).factorial:ℂ)*((Real.sqrt Real.pi:ℝ):ℂ)/(2:ℂ)^(2*k) := by
  have e₁ : (k:ℂ)+1/2+1/2 = (k:ℂ)+1 := by ring
  have e₂ : 2*((k:ℂ)+1/2) = ((2*k:ℕ):ℂ)+1 := by push_cast; ring
  have e₃ : 1-2*((k:ℂ)+1/2) = -((2*k:ℕ):ℂ) := by push_cast; ring
  rw [← Gamma_nat_eq_factorial k, ← e₁, Gamma_mul_Gamma_add_half,
    e₃, e₂, Gamma_nat_eq_factorial, cpow_neg, cpow_natCast, div_eq_mul_inv]
  ring

private theorem betaDensity_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (betaDensity z) (Ioo (0:ℝ) 1) :=
  (betaIntegral_convergent (by norm_num : 0 < (1/2:ℂ).re) hz).1.mono_set Ioo_subset_Ioc_self

private theorem beta_moment {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, (t:ℂ)^k*betaDensity z t) =
      Gamma ((k:ℂ)+1/2)*Gamma z/Gamma (z+1/2+k) := by
  have hp : 0 < ((k:ℂ)+1/2).re := by
    simp only [add_re, natCast_re, show (1/2:ℂ).re = 1/2 by norm_num]
    positivity
  have hg : Gamma (z+1/2+k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re, show (1/2:ℂ).re = 1/2 by norm_num]
    positivity)
  have e : ((k:ℂ)+1/2)+z = z+1/2+k := by ring
  have h := Gamma_mul_Gamma_eq_betaIntegral hp hz
  rw [e, mul_comm (Gamma (z+1/2+k))] at h
  rw [← (eq_div_iff hg).mpr h.symm, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp [betaDensity]
  rw [← mul_assoc, ← cpow_natCast, ← cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne')]
  congr 2
  ring

/-- Beta integral for `₀F₁`, with equal even moments on the two halves
of the original symmetric interval. -/
theorem beta_cosh_integral {z : ℂ} (hz : 0 < z.re) (w : ℂ) :
    (∫ t in Ioo (0:ℝ) 1, cosh (w*(Real.sqrt t:ℂ))*betaDensity z t) =
      (Real.sqrt Real.pi:ℂ)*Gamma z*
        regularizedHGFun 0 ({z+1/2} : Multiset ℂ) (w^2/4) := by
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let F (k : ℕ) (t : ℝ) := (w*(Real.sqrt t:ℂ))^(2*k)/((2*k).factorial:ℂ)*betaDensity z t
  let C (k : ℕ) := ‖w‖^(2*k)/((2*k).factorial:ℝ)
  let B (k : ℕ) (t : ℝ) := C k*‖betaDensity z t‖
  have hi : Integrable (betaDensity z) μ := betaDensity_integrable hz
  have ae : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have bound (k : ℕ) : ∀ᵐ t ∂μ, ‖F k t‖ ≤ B k t := ae.mono fun t ht => by
    have ht₁ : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2.le
    change ‖(w*(Real.sqrt t:ℂ))^(2*k)/((2*k).factorial:ℂ)*betaDensity z t‖ ≤ _
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t), B, C]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) ht₁) _) (by positivity)
  have hC : HasSum C (Real.cosh ‖w‖) := Real.hasSum_cosh ‖w‖
  have meas (k : ℕ) : AEStronglyMeasurable (F k) μ := by
    exact (((continuous_const.mul (continuous_ofReal.comp Real.continuous_sqrt)).pow (2*k)).div_const
      ((2*k).factorial:ℂ)).aestronglyMeasurable.mul hi.1
  have integrable : Integrable (fun t => ∑' k, B k t) μ := by
    simp only [B, tsum_mul_right, hC.tsum_eq]
    exact hi.norm.const_mul _
  have H : HasSum (fun k => ∫ t, F k t ∂μ)
      (∫ t in Ioo (0:ℝ) 1, cosh (w*(Real.sqrt t:ℂ))*betaDensity z t) :=
    hasSum_integral_of_dominated_convergence B meas bound
      (ae_of_all _ fun t => hC.summable.mul_right ‖betaDensity z t‖) integrable
      (ae_of_all _ fun t => ((w*(Real.sqrt t:ℂ)).hasSum_cosh.mul_right (betaDensity z t)))
  rw [← H.tsum_eq, regularized_zero_one_eq, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have pointwise : ∀ᵐ t ∂μ, F k t =
      (w^(2*k)/((2*k).factorial:ℂ))*((t:ℂ)^k*betaDensity z t) := ae.mono fun t ht => by
    have e : (Real.sqrt t:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht.1.le
    dsimp [F]
    rw [mul_pow, pow_mul (Real.sqrt t:ℂ), e]
    ring
  rw [integral_congr_ae pointwise, integral_const_mul, beta_moment hz]
  have hf (n : ℕ) : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hg : Gamma (z+1/2+k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, natCast_re, show (1/2:ℂ).re = 1/2 by norm_num]
    positivity)
  have eq := half_gamma_factorial k
  rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))] at eq
  rw [pow_mul (2:ℂ)] at eq
  norm_num at eq
  simp only [div_pow, pow_mul w 2 k]
  generalize Gamma (z+1/2+k) = G at hg ⊢
  generalize Gamma ((k:ℂ)+1/2) = U at eq ⊢
  field_simp [hf, hg]
  linear_combination (w^2)^k*Gamma z*eq

/-- Exact shared Beta integral in which the fast and rescaled slow
velocities have the same hypergeometric factor. -/
theorem regularized_wave_beta {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (s : ℂ)
    (hs : 0 < s.re) :
    let z := ((b:ℂ)+1)*s+1/2
    (∫ t in Ioo (0:ℝ) 1, cosh (((2*Real.sqrt (b*r):ℝ):ℂ)*s*(Real.sqrt t:ℂ))*
        betaDensity z t) =
      (Real.sqrt Real.pi:ℂ)*Gamma z*
        regularizedHGFun 0 ({1+((b:ℂ)+1)*s} : Multiset ℂ) ((b*r:ℝ)*s^2) := by
  let z := ((b:ℂ)+1)*s+1/2
  have Z : 0 < z.re := by
    dsimp [z]
    simp only [add_re, mul_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero, zero_mul,
      sub_zero, show (1/2:ℂ).re = 1/2 by norm_num]
    positivity
  have e₁ : z+1/2 = 1+((b:ℂ)+1)*s := by dsimp [z]; ring
  have e₂ : (((2*Real.sqrt (b*r):ℝ):ℂ)*s)^2/4 = ((b*r:ℝ):ℂ)*s^2 := by
    have SQ : ((Real.sqrt (b*r):ℝ):ℂ)^2 = ((b*r:ℝ):ℂ) := by
      exact_mod_cast Real.sq_sqrt (mul_nonneg hb.le hr)
    push_cast
    rw [mul_pow, mul_pow, SQ, ofReal_mul]
    ring
  simpa only [e₁,e₂] using beta_cosh_integral Z (((2*Real.sqrt (b*r):ℝ):ℂ)*s)

end GLZ.WaveNodes
