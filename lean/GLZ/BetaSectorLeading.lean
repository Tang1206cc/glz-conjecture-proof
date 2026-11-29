module

public import GLZ.BetaSectorLaplace
public import GLZ.BetaScaledDensityMatch

/-! The leading half-Gamma integral has the same principal branch on
each admissible density ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory GLZ.GammaExpectation

theorem betaScaledDensityLeading_lower {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    1/2 ≤ betaScaledDensityLeading g := by
  let A := betaScaledLeading (betaLocalGamma g)
  let x := betaStationary g
  have Ap : 0 < A := betaScaledLeading_pos _
  have A₁ : A ≤ 1 := by
    have h := betaLocalGamma_unit hg
    have b := pow_le_pow_left₀ h.1 h.2 2
    unfold A betaScaledLeading
    have c : betaLocalGamma g ^ 2 ≤ 1 := b.trans_eq (by norm_num)
    linarith only [c]
  have Xp : 0 < 1-x^2 := (betaStationary_spec g).1
  have B : 0 < Real.sqrt A*Real.sqrt (1-x^2) :=
    mul_pos (Real.sqrt_pos.mpr Ap) (Real.sqrt_pos.mpr Xp)
  have B₁ : Real.sqrt A*Real.sqrt (1-x^2) ≤ 1 := by
    simpa only [mul_one,Real.sqrt_one] using
      mul_le_mul (Real.sqrt_le_sqrt A₁) (Real.sqrt_le_sqrt (show 1-x^2 ≤ 1 by nlinarith))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  change 1/2 ≤ (1-x)/(Real.sqrt A*Real.sqrt (1-x^2))
  apply (le_div_iff₀ B).mpr
  have Q : x ≤ 5/12 := (betaStationary_le_five_twelfths hg).2
  linarith only [Q,B₁]

theorem betaTimeRoot_eq_cpow (g : ℝ) (v : ℂ) :
    (Real.sqrt (betaScaledLeading (betaLocalGamma g)):ℂ)*betaScaledTimeRoot g v = v^(1/2:ℂ) := by
  let A := betaScaledLeading (betaLocalGamma g)
  have p : 0 < A := betaScaledLeading_pos _
  rw [betaScaledTimeRoot,div_eq_mul_inv,← ofReal_inv]
  have h : v.arg+((A⁻¹:ℝ):ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [arg_ofReal_of_nonneg (inv_pos.mpr p).le,add_zero] using v.arg_mem_Ioc
  rw [Complex.mul_cpow h,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    ← ofReal_cpow (inv_pos.mpr p).le,← Real.sqrt_eq_rpow,Real.sqrt_inv,ofReal_inv]
  rw [mul_left_comm,mul_inv_cancel₀ (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'),mul_one]

noncomputable def betaSectorLeadingModel (g : ℝ) (v : ℂ) : ℂ :=
  (betaScaledDensityLeading g:ℂ)*v^(-(1/2):ℂ)

theorem betaSectorLeadingModel_integrable (g : ℝ) {ζ z : ℂ}
    (h : 0 < (ζ*z).re) :
    IntegrableOn (fun y : ℝ => Complex.exp (-ζ*(z*(y:ℂ)))*betaSectorLeadingModel g (z*(y:ℂ))) (Ioi 0) := by
  let B := (betaScaledDensityLeading g:ℂ)*z^(-(1/2):ℂ)
  let K := GammaLaplace.kernel (1/2:ℝ) (ζ*z)
  have mK := GammaLaplace.kernel_measurable (1/2:ℝ) (ζ*z)
  have iK : IntegrableOn K (Ioi 0) := by
    apply (gammaRadialWeight_integrable (show 0 < (1/2:ℝ) by norm_num) h).mono' mK.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
    exact (GammaLaplace.norm_kernel (1/2:ℝ) (ζ*z) hy).le
  apply (iK.const_mul B).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with y hy
  have Y : 0 < y := hy
  have branch : z.arg+(y:ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [arg_ofReal_of_nonneg Y.le,add_zero] using z.arg_mem_Ioc
  unfold B K GammaLaplace.kernel betaSectorLeadingModel
  rw [Complex.mul_cpow branch,show ((1/2:ℝ):ℂ)-1 = -(1/2:ℂ) by norm_num]
  ring_nf

theorem betaSectorLeadingModel_integral (g : ℝ) {ζ z : ℂ} (hz : z ≠ 0)
    (h : 0 < (ζ*z).re)
    (harg : ζ.arg+z.arg ∈ Ioc (-Real.pi) Real.pi) :
    z*(∫ y in Ioi (0:ℝ), Complex.exp (-ζ*(z*(y:ℂ)))*
      betaSectorLeadingModel g (z*(y:ℂ))) =
      ((betaScaledDensityLeading g*Real.sqrt Real.pi:ℝ):ℂ)/ζ^(1/2:ℂ) := by
  let A : ℂ := betaScaledDensityLeading g
  let B := A*z^(-(1/2):ℂ)
  have e : (∫ y in Ioi (0:ℝ), Complex.exp (-ζ*(z*(y:ℂ)))*
      betaSectorLeadingModel g (z*(y:ℂ))) = B*GammaLaplace.transform (1/2:ℝ) (ζ*z) := by
    rw [GammaLaplace.transform,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y (hy : 0 < y)
    have branch : z.arg+(y:ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
      simpa only [arg_ofReal_of_nonneg hy.le,add_zero] using z.arg_mem_Ioc
    unfold B A GammaLaplace.kernel betaSectorLeadingModel
    dsimp only
    rw [Complex.mul_cpow branch,show ((1/2:ℝ):ℂ)-1 = -(1/2:ℂ) by norm_num,
      show -ζ*(z*(y:ℂ)) = -(ζ*z)*(y:ℂ) by ring]
    ring
  have np : ζ*z ≠ 0 := fun q => h.ne' (by rw [q,zero_re])
  have zp : z^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hz
  have Z : (z^(1/2:ℂ))^2 = z := by
    rw [← Complex.cpow_nat_mul,show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]
  have pp : (ζ*z).arg ≠ Real.pi := (arg_lt_pi_iff.mpr (Or.inl h.le)).ne
  have gp : (Real.pi:ℂ)^(1/2:ℂ) = (Real.sqrt Real.pi:ℂ) := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,← ofReal_cpow Real.pi_pos.le,← Real.sqrt_eq_rpow]
  rw [e,GammaLaplace.transform_eq (show 0 < (1/2:ℝ) by norm_num) h,
    show ((1/2:ℝ):ℂ) = (1/2:ℂ) by norm_num,Complex.Gamma_one_half_eq,
    gp,Complex.inv_cpow _ _ pp,Complex.mul_cpow harg,ofReal_mul]
  conv_lhs => lhs; rw [← Z]
  change _ = A*(Real.sqrt Real.pi:ℂ)/ζ^(1/2:ℂ)
  have q : ζ^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
    (fun v => np (by rw [v,zero_mul]))
  unfold B
  rw [Complex.cpow_neg]
  field_simp [zp,q] <;> ring

noncomputable def betaSectorNormalized (g : ℝ) (ζ z : ℂ) : ℂ :=
  (ζ^(1/2:ℂ)*z/((betaScaledDensityLeading g*Real.sqrt Real.pi:ℝ):ℂ))*
    ∫ y in Ioi (0:ℝ), betaSectorLaplaceDensity g ζ z y

theorem betaSectorNormalized_sub_one {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {ζ z : ℂ}
    (hz : z ∈ betaTimeSector) (h : 0 < (ζ*z).re)
    (harg : ζ.arg+z.arg ∈ Ioc (-Real.pi) Real.pi) :
    betaSectorNormalized g ζ z-1 =
      (ζ^(1/2:ℂ)*z/((betaScaledDensityLeading g*Real.sqrt Real.pi:ℝ):ℂ))*
      ∫ y in Ioi (0:ℝ), Complex.exp (-ζ*(z*(y:ℂ)))*
        (betaSectorDensity g (z*(y:ℂ))-betaSectorLeadingModel g (z*(y:ℂ))) := by
  have zR : 0 < z.re := hz.1
  have nz : z ≠ 0 := fun e => zR.ne' (by rw [e,zero_re])
  have D : z ∈ betaSectorLaplaceDomain ζ := ⟨hz,by
    change 0 < betaSectorLaplaceRate ζ z
    unfold betaSectorLaplaceRate
    positivity⟩
  have i₁ := betaSectorLaplaceDensity_integrable hg D
  have i₂ := betaSectorLeadingModel_integrable g h
  have Z : (ζ^(1/2:ℂ)*z/((betaScaledDensityLeading g*Real.sqrt Real.pi:ℝ):ℂ))*
      (∫ y in Ioi (0:ℝ), Complex.exp (-ζ*(z*(y:ℂ)))*betaSectorLeadingModel g (z*(y:ℂ))) = 1 := by
    rw [show ∀ (U k z I : ℂ), U*z/k*I = U/k*(z*I) by intros; ring,
      betaSectorLeadingModel_integral g nz h harg]
    have n : ζ^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr
      (fun v => h.ne' (by rw [v,zero_mul,zero_re]))
    have p : 0 < betaScaledDensityLeading g := (by norm_num : (0:ℝ) < 1/2).trans_le
      (betaScaledDensityLeading_lower hg)
    have k := ofReal_ne_zero.mpr (mul_pos p (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    field_simp [n,k]
  simp only [mul_sub]
  change _ = _*(∫ y in Ioi (0:ℝ), betaSectorLaplaceDensity g ζ z y-
    Complex.exp (-ζ*(z*(y:ℂ)))*betaSectorLeadingModel g (z*(y:ℂ)))
  rw [integral_sub i₁ i₂,betaSectorNormalized,mul_sub,Z]

end GLZ.WaveNodes
