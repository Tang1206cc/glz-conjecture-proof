module

public import GLZ.BetaSectorLeading
public import GLZ.BetaScaledDensityError
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Laplace integration turns the local Beta density error into two
positive Gamma moments and an explicitly bounded exponential tail. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Filter GLZ.GammaExpectation

private theorem betaSectorLeadingModel_error {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ betaTimeSector) (hu : ‖z‖ = 1)
    {y : ℝ} (yp : 0 < y) (hy : y ≤ 1/5) :
    ‖betaSectorDensity g (z*(y:ℂ))-betaSectorLeadingModel g (z*(y:ℂ))‖ ≤
      betaScaledDensityLeading g*((1/2)*y^(1/2:ℝ)+300*y^(3/2:ℝ)) := by
  let v := z*(y:ℂ)
  let A := betaScaledDensityLeading g
  let U := betaScaledDensityPair (betaLocalGamma g) (betaScaledTimeRoot g v)
  have p : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1/2).trans (betaScaledDensityLeading_lower hg)
  have n : ‖v‖ = y := by rw [show v = z*(y:ℂ) by rfl,norm_mul,hu,norm_real,Real.norm_of_nonneg yp.le,one_mul]
  have h : ‖v‖ < 21/100 := by rw [n]; exact hy.trans_lt (by norm_num)
  have r := betaSectorDensity_times_scaledRoot hg (betaTimeSector_real_scale hz yp) h
  rw [betaTimeRoot_eq_cpow] at r
  change v^(1/2:ℂ)*betaSectorDensity g v = (A:ℂ)*U at r
  have v₀ : v ≠ 0 := by intro e; rw [e,norm_zero] at n; linarith only [n,yp]
  have N : v^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr v₀
  have eq : betaSectorDensity g v-betaSectorLeadingModel g v = (A:ℂ)*(U-1)*v^(-(1/2):ℂ) := by
    unfold betaSectorLeadingModel
    rw [Complex.cpow_neg]
    change betaSectorDensity g v-(A:ℂ)*(v^(1/2:ℂ))⁻¹ =
      (A:ℂ)*(U-1)*(v^(1/2:ℂ))⁻¹
    field_simp [N]
    linear_combination r
  change ‖betaSectorDensity g v-betaSectorLeadingModel g v‖ ≤ _
  rw [eq,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg p,
    show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by norm_num,norm_cpow_real,n]
  have b := betaScaledTimeDensity_error hg h
  change ‖U-1‖ ≤ _ at b
  rw [n] at b
  have R₁ : y^(1/2:ℝ) = y*y^(-(1/2):ℝ) := by
    calc
      _ = y^((1:ℝ)+ -(1/2:ℝ)) := by congr 1 <;> norm_num
      _ = _ := by rw [Real.rpow_add yp,Real.rpow_one]
  have R₃ : y^(3/2:ℝ) = y^2*y^(-(1/2):ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_add yp]
    congr 1 <;> norm_num
  rw [R₁,R₃]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b p) (Real.rpow_nonneg yp.le _))).trans_eq (by ring)

private theorem norm_betaSectorLeadingModel_error_tail {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ betaTimeSector) (hu : ‖z‖ = 1)
    {y : ℝ} (hy : 1/5 < y) :
    ‖betaSectorDensity g (z*(y:ℂ))-betaSectorLeadingModel g (z*(y:ℂ))‖ ≤ 510*betaScaledDensityLeading g := by
  let v := z*(y:ℂ)
  let A := betaScaledDensityLeading g
  have p : 1/2 ≤ A := betaScaledDensityLeading_lower hg
  have p₀ : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1/2).trans p
  have yp : 0 < y := (by norm_num : (0:ℝ) < 1/5).trans hy
  have n : ‖v‖ = y := by rw [show v = z*(y:ℂ) by rfl,norm_mul,hu,norm_real,Real.norm_of_nonneg yp.le,one_mul]
  have E (u : ℝ) (h : 1/5 ≤ u) : (Real.sqrt u)⁻¹ ≤ 9/4 := by
    have b : (4/9:ℝ) ≤ Real.sqrt u := by
      calc
        _ = Real.sqrt ((4/9:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ _ := Real.sqrt_le_sqrt ((by norm_num : (4/9:ℝ)^2 ≤ 1/5).trans h)
    exact (inv_anti₀ (by norm_num) b).trans_eq (by norm_num)
  have e := norm_betaSectorDensity hg (betaTimeSector_real_scale hz yp)
  change ‖betaSectorDensity g v‖ ≤ _ at e
  rw [n,div_eq_mul_inv] at e
  have e₀ := e.trans (mul_le_mul_of_nonneg_left (E (min 1 y) (le_min (by norm_num) hy.le)) (by norm_num))
  have e₁ : ‖betaSectorLeadingModel g v‖ ≤ A*(9/4) := by
    rw [betaSectorLeadingModel,norm_mul,norm_real,Real.norm_of_nonneg p₀,
      show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by norm_num,norm_cpow_real,n,
      Real.rpow_neg yp.le,← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (E y hy.le) p₀
  apply (norm_sub_le _ _).trans
  change ‖betaSectorDensity g v‖+‖betaSectorLeadingModel g v‖ ≤ 510*A
  linarith only [e₀,e₁,p]

theorem betaSectorNormalized_error {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {ζ z : ℂ}
    (hz : z ∈ betaTimeSector) (hu : ‖z‖ = 1) (h : 0 < (ζ*z).re)
    (harg : ζ.arg+z.arg ∈ Ioc (-Real.pi) Real.pi) :
    let d := (ζ*z).re
    ‖betaSectorNormalized g ζ z-1‖ ≤
      (Real.sqrt ‖ζ‖/Real.sqrt Real.pi)*
        ((1/2)*gammaRadialMass (3/2) d+300*gammaRadialMass (5/2) d+510*Real.exp (-d/5)/d) := by
  let d := (ζ*z).re
  let A := betaScaledDensityLeading g
  let G (y : ℝ) := Complex.exp (-ζ*(z*(y:ℂ)))*
    (betaSectorDensity g (z*(y:ℂ))-betaSectorLeadingModel g (z*(y:ℂ)))
  let L (y : ℝ) := (1/2)*gammaRadialWeight (3/2) d y+300*gammaRadialWeight (5/2) d y
  let T := (Ioi (1/5:ℝ)).indicator (fun y : ℝ => 510*Real.exp (-d*y))
  let U (y : ℝ) := A*(L y+T y)
  let μ := volume.restrict (Ioi (0:ℝ))
  have p : 0 < A := (by norm_num : (0:ℝ) < 1/2).trans_le (betaScaledDensityLeading_lower hg)
  have H : z ∈ betaSectorLaplaceDomain ζ := ⟨hz,by
    change 0 < betaSectorLaplaceRate ζ z
    have e := hz.1
    unfold betaSectorLaplaceRate
    positivity⟩
  have i₁ := betaSectorLaplaceDensity_integrable hg H
  have i₂ := betaSectorLeadingModel_integrable g h
  have iG : Integrable G μ := by
    have e : G = fun y => betaSectorLaplaceDensity g ζ z y-
        Complex.exp (-ζ*(z*(y:ℂ)))*betaSectorLeadingModel g (z*(y:ℂ)) := by
      funext y
      unfold G betaSectorLaplaceDensity
      rw [mul_sub]
    rw [e]
    exact i₁.sub i₂
  have iL : Integrable L μ :=
    ((gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 3/2) h).const_mul (1/2:ℝ)).add
      ((gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 5/2) h).const_mul 300)
  have iT : Integrable T μ := by
    have q := (integrableOn_exp_mul_Ioi (neg_neg_of_pos h) (0:ℝ)).const_mul (510:ℝ)
    exact ((show Integrable (fun y : ℝ => 510*Real.exp (-d*y)) μ from q).indicator measurableSet_Ioi)
  have b : (∫ y, ‖G y‖ ∂μ) ≤ ∫ y, U y ∂μ := by
    apply integral_mono_ae iG.norm ((iL.add iT).const_mul A)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y (yp : 0 < y)
    have e : ‖Complex.exp (-ζ*(z*(y:ℂ)))‖ = Real.exp (-d*y) := by
      rw [norm_exp,← mul_assoc,neg_mul,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    change ‖G y‖ ≤ A*(L y+T y)
    unfold G
    rw [norm_mul,e]
    rcases le_or_gt y (1/5) with q | q
    · unfold T
      rw [indicator_of_notMem (show y ∉ Ioi (1/5:ℝ) from not_lt.mpr q),add_zero]
      have s := mul_le_mul_of_nonneg_left (betaSectorLeadingModel_error hg hz hu yp q) (Real.exp_pos (-d*y)).le
      unfold L gammaRadialWeight
      rw [show (3/2-1:ℝ) = 1/2 by norm_num, show (5/2-1:ℝ) = 3/2 by norm_num]
      exact s.trans_eq (by ring)
    · unfold T
      rw [indicator_of_mem (show y ∈ Ioi (1/5:ℝ) from q)]
      have L₀ : 0 ≤ L y := by unfold L gammaRadialWeight; positivity
      calc
        _ ≤ Real.exp (-d*y)*(510*A) :=
          mul_le_mul_of_nonneg_left (norm_betaSectorLeadingModel_error_tail hg hz hu q) (Real.exp_pos _).le
        _ ≤ _ := by nlinarith only [mul_nonneg p.le L₀]
  have Q : (∫ y, T y ∂μ) = 510*Real.exp (-d/5)/d := by
    unfold T μ
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1/5)),integral_const_mul,
      integral_exp_mul_Ioi (a := -d) (neg_neg_of_pos h)]
    ring
  have R : (∫ y, U y ∂μ) =
      A*((1/2)*gammaRadialMass (3/2) d+300*gammaRadialMass (5/2) d+510*Real.exp (-d/5)/d) := by
    unfold U
    rw [integral_const_mul,integral_add iL iT,Q]
    unfold L
    rw [integral_add
      ((gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 3/2) h).const_mul (1/2:ℝ))
      ((gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 5/2) h).const_mul (300:ℝ)),
      integral_const_mul,integral_const_mul]
    have dp : 0 < d := h
    rw [integral_gammaRadialWeight (m := 3/2) (by norm_num) dp,
      integral_gammaRadialWeight (m := 5/2) (by norm_num) dp]
  rw [betaSectorNormalized_sub_one hg hz h harg,norm_mul]
  change ‖ζ^(1/2:ℂ)*z/((A*Real.sqrt Real.pi:ℝ):ℂ)‖*‖∫ y, G y ∂μ‖ ≤ _
  rw [norm_div,norm_mul,hu,mul_one,norm_real,Real.norm_of_nonneg (by positivity),
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,norm_cpow_real,← Real.sqrt_eq_rpow]
  have F := (norm_integral_le_integral_norm G).trans (b.trans_eq R)
  apply (mul_le_mul_of_nonneg_left F (by positivity)).trans_eq
  rw [← mul_assoc,show Real.sqrt ‖ζ‖/(A*Real.sqrt Real.pi)*A = Real.sqrt ‖ζ‖/Real.sqrt Real.pi by
    field_simp [p.ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']]

end GLZ.WaveNodes
