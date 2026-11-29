module

public import GLZ.BinetLaplace
public import GLZ.GammaRadialTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Near zero the scaled Binet derivative has a strict real lower
bound from the limiting value of its Laplace kernel. -/

@[expose] public section

namespace GLZ.Binet

open Set MeasureTheory Filter Complex GLZ.GammaExpectation

private theorem binet_kernel_half_gap {t : ℝ} (ht : 0 < t) :
    0 ≤ 1/2-kernel t ∧ 1/2-kernel t ≤ (Real.sqrt t)⁻¹ := by
  refine ⟨sub_nonneg.mpr (kernel_le_half ht),?_⟩
  rcases le_or_gt t 1 with h|h
  · have p := Real.sqrt_le_sqrt h
    rw [Real.sqrt_one] at p
    have q := one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr ht,p⟩
    linarith only [q,kernel_nonneg ht]
  · have e : Real.sqrt t ≤ t := (Real.sqrt_le_iff).mpr
      ⟨ht.le,by simpa only [pow_two] using le_mul_of_one_le_right ht.le h.le⟩
    have r := inv_anti₀ (Real.sqrt_pos.mpr ht) e
    rw [kernel_eq_exp ht]
    have n : 0 ≤ 1/(Real.exp t-1) := div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le))
    simp only [one_div] at n ⊢
    linarith only [r,n]

theorem binet_logarithmic_derivative_near_zero {z : ℂ} (hz : 0 < z.re)
    (hc : (3/10)*‖z‖ ≤ z.re) (hs : ‖z‖ ≤ 1/200) : 1/4 ≤ (z*moment 1 z).re := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let E (t : ℝ) := Complex.exp (-z*(t:ℂ))
  let F (t : ℝ) := ((1/2-kernel t:ℝ):ℂ)*E t
  let M := gammaRadialMass (1/2) z.re
  have z₀ : z ≠ 0 := fun e => hz.ne' (by rw [e,zero_re])
  have zp := norm_pos_iff.mpr z₀
  have iE : Integrable E μ := integrableOn_exp_mul_complex_Ioi (by simpa only [neg_re] using neg_neg_of_pos hz) 0
  have j : (∫ t, E t ∂μ) = z⁻¹ := by
    unfold E μ
    rw [integral_exp_mul_complex_Ioi (by simpa only [neg_re] using neg_neg_of_pos hz),ofReal_zero,
      mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]
  have p (t : ℝ) (ht : 0 < t) : ‖F t‖ ≤ gammaRadialWeight (1/2) z.re t := by
    obtain ⟨l,u⟩ := binet_kernel_half_gap ht
    unfold F E gammaRadialWeight
    rw [norm_mul,norm_real,Real.norm_of_nonneg l,norm_exp,show (1/2:ℝ)-1 = -(1/2) by norm_num,
      Real.rpow_neg ht.le,← Real.sqrt_eq_rpow]
    simp only [neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_right u (Real.exp_pos _).le
  have w := gammaRadialWeight_integrable (m := 1/2) (by norm_num) hz
  have G : EqOn F (fun t => (1/2:ℂ)*E t-integrand 1 z t) (Ioi (0:ℝ)) := by
    intro t ht
    unfold F E integrand density
    dsimp only
    rw [pow_one,div_mul_cancel₀ _ (show 0<t from ht).ne']
    push_cast
    ring
  have J : (∫ t, F t ∂μ) = (1/2:ℂ)*z⁻¹-moment 1 z := by
    unfold moment
    change (∫ t in Ioi (0:ℝ), F t) = _
    rw [setIntegral_congr_fun measurableSet_Ioi G,integral_sub (iE.const_mul _) (integrand_integrable hz 1),
      integral_const_mul,j]
  have A : ‖∫ t, F t ∂μ‖ ≤ M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have t := integral_mono_of_nonneg (Eventually.of_forall (fun t => norm_nonneg (F t))) w
      ((ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi).mono fun t ht => p t ht)
    exact t.trans_eq (integral_gammaRadialWeight (by norm_num : (0:ℝ) < 1/2) hz)
  have V : z*moment 1 z-1/2 = -z*(∫ t, F t ∂μ) := by
    rw [J]
    field_simp [z₀] <;> ring
  have H : ‖z‖*M ≤ 1/4 := by
    unfold M gammaRadialMass
    rw [Real.Gamma_one_half_eq,← Real.sqrt_eq_rpow,← mul_div_assoc]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hz)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt hz.le]
    have g : ‖z‖*Real.pi ≤ (3/10)*(1/4:ℝ)^2 := by
      have u := mul_le_mul hs (show Real.pi ≤ 16/5 by linarith only [Real.pi_lt_d4])
        Real.pi_pos.le (by norm_num)
      linarith only [u]
    have X := mul_le_mul_of_nonneg_right g zp.le
    have Y := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (1/4)^2 by norm_num)
    nlinarith only [X,Y]
  have B : ‖z*moment 1 z-1/2‖ ≤ 1/4 := by
    rw [V,norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_left A zp.le).trans H
  have q := (abs_le.mp ((abs_re_le_norm _).trans B)).1
  rw [sub_re,show (1/2:ℂ).re = 1/2 by norm_num] at q
  linarith only [q]

end GLZ.Binet
