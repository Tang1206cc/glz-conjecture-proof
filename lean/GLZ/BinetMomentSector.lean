module

public import GLZ.BinetKernelSeries
public import GLZ.BinetSineLaplace
public import GLZ.BinetLaplace
public import GLZ.ComplexRightSector
public import GLZ.GammaRadialTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.PSeries

/-! The logarithmic derivative of the Binet remainder lies in the
symmetric sector determined by its right-half-plane argument. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set Filter MeasureTheory GLZ.GammaExpectation

private noncomputable def binetSeriesDensity (z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  z*((2*t/(t^2+binetSeriesRate n^2):ℝ):ℂ)*Complex.exp (-z*(t:ℂ))

private noncomputable def binetOscillatoryDensity (z : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  ((2*u*Real.exp (-binetSeriesRate n*u):ℝ):ℂ)*(z/(z^2+(u:ℂ)^2))

private theorem binetSeries_majorant {z : ℂ} (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖binetSeriesDensity z n t‖ ≤ (2*‖z‖/binetSeriesRate n^2)*gammaRadialWeight 2 z.re t := by
  let ν := binetSeriesRate n
  have np : 0 < ν := binetSeriesRate_pos n
  have d : 2*t/(t^2+ν^2) ≤ 2*t/ν^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos np _) (le_add_of_nonneg_left (sq_nonneg t))
  unfold binetSeriesDensity gammaRadialWeight
  have P : 0 ≤ 2*t/(t^2+ν^2) := by positivity
  rw [norm_mul,norm_mul,norm_real,Real.norm_of_nonneg P,norm_exp,
    show (-z*(t:ℂ)).re = -z.re*t by simp [mul_re],show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (norm_nonneg _))
    (Real.exp_pos _).le).trans_eq (by change ‖z‖*(2*t/ν^2)*_ = _; ring)

private theorem binetSeries_integrable {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (binetSeriesDensity z n) (Ioi 0) := by
  have C := (gammaRadialWeight_integrable (m := 2) (by norm_num) hz).const_mul (2*‖z‖/binetSeriesRate n^2)
  have p : Continuous (binetSeriesDensity z n) := by
    unfold binetSeriesDensity
    fun_prop (disch := intro x; have h := binetSeriesRate_pos n; positivity)
  apply C.mono' p.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact binetSeries_majorant n ht

private theorem binetSeries_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n => ∫ t in Ioi (0:ℝ), ‖binetSeriesDensity z n t‖) := by
  let M := gammaRadialMass 2 z.re
  have s : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    have q := (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
    have a (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_nonneg (by positivity)
    simpa only [a,Real.rpow_two] using q
  refine (s.mul_left (2*‖z‖*M/(2*Real.pi)^2)).of_norm_bounded (fun n => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  let d := 2*‖z‖/binetSeriesRate n^2
  have Q : IntegrableOn (fun t => d*gammaRadialWeight 2 z.re t) (Ioi 0) :=
    (gammaRadialWeight_integrable (m := 2) (by norm_num) hz).const_mul _
  apply (setIntegral_mono_on (binetSeries_integrable hz n).norm Q measurableSet_Ioi
    (fun t ht => binetSeries_majorant n ht)).trans
  rw [integral_const_mul,integral_gammaRadialWeight (by norm_num : (0:ℝ) < 2) hz]
  apply le_of_eq
  unfold d M binetSeriesRate
  rw [mul_pow]
  simp only [div_eq_mul_inv,mul_inv,one_mul]
  ring

private theorem binetSeries_eq_oscillatory {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (binetOscillatoryDensity z n) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), binetSeriesDensity z n t) =
        ∫ u in Ioi (0:ℝ), binetOscillatoryDensity z n u := by
  let ν := binetSeriesRate n
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (s u : ℝ) := (2:ℂ)*z*(Real.exp (-ν*u):ℂ)*
    (Real.sin (s*u):ℂ)*Complex.exp (-z*(s:ℂ))
  have νp : 0 < ν := binetSeriesRate_pos n
  have m : Continuous (fun p : ℝ×ℝ => F p.1 p.2) := by unfold F; fun_prop
  have w := (gammaRadialWeight_integrable (m := 2) (by norm_num) hz).mul_prod
    (gammaRadialWeight_integrable (m := 2) (by norm_num) νp)
  have i : Integrable (fun p : ℝ×ℝ => F p.1 p.2) (μ.prod μ) := by
    apply (w.const_mul (2*‖z‖)).mono' m.aestronglyMeasurable
    have ae₀ : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae ae₀,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae ae₀] with p ps pu
    change ‖F p.1 p.2‖ ≤ 2*‖z‖*(gammaRadialWeight 2 z.re p.1*gammaRadialWeight 2 ν p.2)
    have s := Real.abs_sin_le_abs (x := p.1*p.2)
    rw [abs_of_nonneg (mul_nonneg ps.le pu.le)] at s
    unfold F gammaRadialWeight
    simp only [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,show (2:ℝ)-1 = 1 by norm_num,
      norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs,
      norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.rpow_one]
    have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s (show 0 ≤ 2*‖z‖*Real.exp (-ν*p.2) by positivity))
      (Real.exp_pos (-z.re*p.1)).le
    nlinarith only [e]
  have E (s : ℝ) : (∫ u, F s u ∂μ) = binetSeriesDensity z n s := by
    have hν : 0 < (ν:ℂ).re := by simpa only [ofReal_re] using νp
    have p : (∫ u, F s u ∂μ) =
        (2:ℂ)*z*Complex.exp (-z*(s:ℂ))*(∫ u, (Real.sin (s*u):ℂ)*Complex.exp (-(ν:ℂ)*(u:ℂ)) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall (fun u => ?_)
      have a : (Real.exp (-ν*u):ℂ) = Complex.exp (-(ν:ℂ)*(u:ℂ)) := by
        rw [ofReal_exp,ofReal_mul,ofReal_neg]
      unfold F
      rw [a]
      ring
    rw [p,integral_sine_laplace hν]
    unfold binetSeriesDensity
    change _ = z*((2*s/(s^2+ν^2):ℝ):ℂ)*_
    push_cast
    rw [add_comm ((ν:ℂ)^2)]
    ring
  have D (u : ℝ) : (∫ s, F s u ∂μ) = binetOscillatoryDensity z n u := by
    have r : (∫ s, F s u ∂μ) =
        (2:ℂ)*z*(Real.exp (-ν*u):ℂ)*(∫ s, (Real.sin (u*s):ℂ)*Complex.exp (-z*(s:ℂ)) ∂μ) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall (fun s => ?_)
      unfold F
      dsimp only
      rw [mul_comm u s,mul_assoc ((2:ℂ)*z*(Real.exp (-ν*u):ℂ))]
    rw [r,integral_sine_laplace hz]
    unfold binetOscillatoryDensity
    change _ = ((2*u*Real.exp (-ν*u):ℝ):ℂ)*_
    simp only [ofReal_mul,ofReal_ofNat,div_eq_mul_inv]
    ring
  constructor
  · exact i.integral_prod_right.congr (Eventually.of_forall D)
  · simp_rw [← E,← D]
    exact (integral_prod _ i).symm.trans (integral_prod_symm _ i)

private theorem binet_reciprocal_sector {z : ℂ} (hz : 0 < z.re) (u : ℝ) :
    InRightSector (|z.im|/z.re) (z/(z^2+(u:ℂ)^2)) := by
  let k := |z.im|/z.re
  let W := z+((u^2:ℝ):ℂ)*z⁻¹
  have zn : z ≠ 0 := fun e => hz.ne' (by rw [e,zero_re])
  have b : InRightSector k z := ⟨hz.le,by unfold k; rw [div_mul_cancel₀ _ hz.ne']⟩
  have j := b.inv.real_mul (sq_nonneg u)
  have w : InRightSector k W := b.add j
  have wp : 0 < W.re := by unfold W; rw [add_re]; exact add_pos_of_pos_of_nonneg hz j.1
  have wn : W ≠ 0 := fun e => wp.ne' (by rw [e,zero_re])
  have e : W*z = z^2+(u:ℂ)^2 := by
    unfold W
    rw [add_mul,mul_assoc,inv_mul_cancel₀ zn,mul_one,← pow_two,ofReal_pow]
  rw [← e,show z/(W*z) = W⁻¹ by field_simp [zn,wn]]
  exact w.inv

theorem binet_logarithmic_derivative_sector {z : ℂ} (hz : 0 < z.re) :
    InRightSector (|z.im|/z.re) (z*moment 1 z) := by
  let F (n : ℕ) := ∫ t in Ioi (0:ℝ), binetSeriesDensity z n t
  have f : Summable F := (binetSeries_summable hz).of_norm_bounded
    (fun _ => norm_integral_le_integral_norm _)
  have e : z*moment 1 z = ∑' n, F n := by
    unfold moment
    rw [← integral_const_mul]
    have J : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), z*integrand 1 z t = ∑' n, binetSeriesDensity z n t := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      unfold integrand density
      rw [pow_one,div_mul_cancel₀ _ (show 0 < t from ht).ne']
      simpa only [binetSeriesDensity,mul_assoc] using
        (((binet_kernel_hasSum ht).mul_left z).mul_right (Complex.exp (-z*(t:ℂ)))).tsum_eq.symm
    rw [integral_congr_ae J,integral_tsum_of_summable_integral_norm (binetSeries_integrable hz) (binetSeries_summable hz)]
  rw [e]
  refine InRightSector.hasSum f.hasSum (fun n => ?_)
  obtain ⟨I,Q⟩ := binetSeries_eq_oscillatory hz n
  change InRightSector (|z.im|/z.re) (∫ t in Ioi (0:ℝ), binetSeriesDensity z n t)
  rw [Q]
  apply InRightSector.integral I
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with u hu
  exact (binet_reciprocal_sector hz u).real_mul (by have h : 0 < u := hu; positivity)

end GLZ.Binet
