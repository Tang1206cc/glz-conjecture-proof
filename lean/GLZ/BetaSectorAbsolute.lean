module

public import GLZ.BetaSectorLeading

/-! The density envelope bounds the normalized transform throughout
an admissible ray, including the low radial range. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory GLZ.GammaExpectation

theorem norm_betaSectorNormalized_le {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {ζ z : ℂ}
    (hz : z ∈ betaTimeSector) (hu : ‖z‖ = 1) (hn : ζ ≠ 0)
    (hd : (2/5)*‖ζ‖ ≤ (ζ*z).re) :
    ‖betaSectorNormalized g ζ z‖ ≤ 600*(1+(Real.sqrt ‖ζ‖)⁻¹) := by
  let d := (ζ*z).re
  let A := betaScaledDensityLeading g
  let R := ‖ζ‖
  let U := Real.sqrt R
  let V := Real.sqrt Real.pi
  let Q := Real.sqrt d
  let J (y : ℝ) := (225/2)*(gammaRadialWeight 1 d y+gammaRadialWeight (1/2) d y)
  have Rp : 0 < R := norm_pos_iff.mpr hn
  have dp : 0 < d := (mul_pos (by norm_num : (0:ℝ) < 2/5) Rp).trans_le hd
  have Up : 0 < U := Real.sqrt_pos.mpr Rp
  have Vp : 0 < V := Real.sqrt_pos.mpr Real.pi_pos
  have Qp : 0 < Q := Real.sqrt_pos.mpr dp
  have A₁ : 1/2 ≤ A := betaScaledDensityLeading_lower hg
  have Ap : 0 < A := (by norm_num : (0:ℝ) < 1/2).trans_le A₁
  have V₁ : 1 ≤ V := by
    unfold V
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
  have iJ : IntegrableOn J (Ioi 0) :=
    ((gammaRadialWeight_integrable zero_lt_one dp).add
      (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) dp)).const_mul _
  have nJ : ‖∫ y in Ioi (0:ℝ), betaSectorLaplaceDensity g ζ z y‖ ≤ (225/2)*(d⁻¹+V/Q) := by
    have mJ : (∫ y in Ioi (0:ℝ), J y) = (225/2)*(d⁻¹+V/Q) := by
      unfold J
      rw [integral_const_mul,integral_add (gammaRadialWeight_integrable zero_lt_one dp)
        (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) dp),
        integral_gammaRadialWeight zero_lt_one dp,
        integral_gammaRadialWeight (by norm_num : (0:ℝ) < 1/2) dp,gammaRadialMass,gammaRadialMass,
        Real.Gamma_one,Real.Gamma_one_half_eq,Real.rpow_one,← Real.sqrt_eq_rpow,one_div]
    rw [← mJ]
    apply norm_integral_le_of_norm_le iJ
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
    have yp : 0 < y := hy
    have a : ‖z*(y:ℂ)‖ = y := by rw [norm_mul,hu,norm_real,Real.norm_of_nonneg yp.le,one_mul]
    have s : (Real.sqrt (min 1 y))⁻¹ ≤ 1+y^(-(1/2):ℝ) := by
      rw [Real.rpow_neg yp.le,← Real.sqrt_eq_rpow]
      rcases le_total y 1 with H | H
      · rw [min_eq_right H]
        linarith only
      · rw [min_eq_left H,Real.sqrt_one,inv_one]
        exact le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have P := norm_betaSectorDensity hg (betaTimeSector_real_scale hz yp)
    rw [a,div_eq_mul_inv] at P
    have E : (-ζ*(z*(y:ℂ))).re = -d*y := by
      rw [show -ζ*(z*(y:ℂ)) = -(ζ*z)*(y:ℂ) by ring,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    unfold betaSectorLaplaceDensity J gammaRadialWeight
    rw [norm_mul,norm_exp,E,
      sub_self,Real.rpow_zero,one_mul,show (1/2-1:ℝ) = -(1/2) by norm_num]
    have H := P.trans (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 225/2))
    exact (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq (by unfold d; ring)
  have p₀ : U/(A*V)*d⁻¹ ≤ 5*U⁻¹ := by
    have E : U/d ≤ (5/2)*U⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ dp Up).mpr
      have h : U*U = R := by rw [← pow_two]; exact Real.sq_sqrt Rp.le
      rw [h]
      linarith only [hd]
    have D : (A*V)⁻¹ ≤ 2 := by
      rw [← one_div]
      apply (div_le_iff₀ (mul_pos Ap Vp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left V₁ Ap.le,A₁]
    calc
      _ = (U/d)*(A*V)⁻¹ := by simp only [div_eq_mul_inv]; ring
      _ ≤ ((5/2)*U⁻¹)*2 := mul_le_mul E D (inv_nonneg.mpr (mul_nonneg Ap.le Vp.le))
        (mul_nonneg (by norm_num) (inv_nonneg.mpr Up.le))
      _ = _ := by ring
  have p₁ : U/(A*V)*(V/Q) ≤ 4 := by
    have H : U/Q ≤ 2 := by
      apply (div_le_iff₀ Qp).mpr
      apply (sq_le_sq₀ Up.le (by positivity)).mp
      rw [mul_pow]
      change Real.sqrt R ^ 2 ≤ (2:ℝ)^2*(Real.sqrt d)^2
      rw [Real.sq_sqrt Rp.le,Real.sq_sqrt dp.le]
      linarith only [hd,Rp]
    have L : A⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ Ap).mpr (by linarith only [A₁])
    calc
      _ = (U/Q)*A⁻¹ := by field_simp [Ap.ne',Vp.ne',Qp.ne'] <;> ring
      _ ≤ 2*2 := mul_le_mul H L (by positivity) (by norm_num)
      _ = _ := by norm_num
  rw [betaSectorNormalized,norm_mul,norm_div,norm_mul,hu,mul_one,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,norm_cpow_real,← Real.sqrt_eq_rpow,
    norm_real,Real.norm_of_nonneg (mul_nonneg Ap.le Vp.le)]
  apply (mul_le_mul_of_nonneg_left nJ (by positivity)).trans
  change U/(A*V)*((225/2)*(d⁻¹+V/Q)) ≤ 600*(1+U⁻¹)
  have pp : 0 ≤ U⁻¹ := inv_nonneg.mpr Up.le
  linarith only [mul_le_mul_of_nonneg_left (add_le_add p₀ p₁) (by norm_num : (0:ℝ) ≤ 225/2),pp]

end GLZ.WaveNodes
