module

public import GLZ.GammaExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Moments of the Gamma variable divided by its mean, with its
second centered moment evaluated exactly for every admissible power. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set Filter MeasureTheory

noncomputable def unitMoment (m p : ℝ) : ℝ :=
  Real.Gamma (m+p)/(Real.Gamma m*m^p)

private theorem unit_power_weight {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (p : ℝ) :
    density m t*(t/m)^p = (m^p)⁻¹*(density m t*t^p) := by
  rw [Real.div_rpow ht.le hm.le]
  ring

theorem unit_power_integrable {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    IntegrableOn (fun t => density m t*(t/m)^p) (Ioi 0) := by
  have h : IntegrableOn (fun t => density m t*t^p) (Ioi 0) := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using
      (density_mul_integrable hp (s := 0) (by norm_num))
  apply (h.const_mul (m^p)⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with t ht
  exact (unit_power_weight hm ht p).symm

theorem integral_unit_power {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m)^p) = unitMoment m p := by
  calc
    _ = ∫ t in Ioi (0:ℝ), (m^p)⁻¹*(density m t*t^p) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact unit_power_weight hm ht p
    _ = _ := by
      rw [integral_const_mul,integral_power hp,unitMoment]
      ring

theorem unitMoment_recurrence {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    unitMoment m (p+1) = ((m+p)/m)*unitMoment m p := by
  unfold unitMoment
  rw [show m+(p+1) = (m+p)+1 by ring,Real.Gamma_add_one hp.ne',
    Real.rpow_add hm,Real.rpow_one]
  have nz := (Real.Gamma_pos_of_pos hm).ne'
  have mz := (Real.rpow_pos_of_pos hm p).ne'
  field_simp [hm.ne',nz,mz]

theorem unitMoment_zero {m : ℝ} (hm : 0 < m) : unitMoment m 0 = 1 := by
  simp only [unitMoment,add_zero,Real.rpow_zero,mul_one,
    div_self (Real.Gamma_pos_of_pos hm).ne']

theorem unitMoment_one {m : ℝ} (hm : 0 < m) : unitMoment m 1 = 1 := by
  have h := unitMoment_recurrence hm (p := 0) (by simpa only [add_zero] using hm)
  simpa only [zero_add,add_zero,div_self hm.ne',one_mul,unitMoment_zero hm] using h

theorem integral_unit_centered_two {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m)^p*(t/m-1)^2) =
      unitMoment m p*(m+p*(p+1))/m^2 := by
  let F (q t : ℝ) := density m t*(t/m)^q
  have h₁ : 0 < m+(p+1) := by linarith
  have h₂ : 0 < m+(p+1+1) := by linarith
  have i₀ : IntegrableOn (F p) (Ioi 0) := unit_power_integrable hm hp
  have i₁ : IntegrableOn (F (p+1)) (Ioi 0) := unit_power_integrable hm h₁
  have i₂ : IntegrableOn (F (p+1+1)) (Ioi 0) := unit_power_integrable hm h₂
  have D (t : ℝ) (ht : 0 < t) :
      density m t*(t/m)^p*(t/m-1)^2 = F (p+1+1) t-2*F (p+1) t+F p t := by
    unfold F
    rw [Real.rpow_add_one (div_pos ht hm).ne',Real.rpow_add_one (div_pos ht hm).ne']
    ring
  calc
    _ = ∫ t in Ioi (0:ℝ), (F (p+1+1) t-2*F (p+1) t)+F p t :=
      setIntegral_congr_fun measurableSet_Ioi D
    _ = _ := by
      have j : IntegrableOn (fun t => F (p+1+1) t-2*F (p+1) t) (Ioi 0) :=
        i₂.sub (i₁.const_mul 2)
      rw [integral_add j i₀,integral_sub i₂ (i₁.const_mul 2),integral_const_mul]
      unfold F
      rw [integral_unit_power hm h₂,integral_unit_power hm h₁,integral_unit_power hm hp,
        unitMoment_recurrence hm h₁,unitMoment_recurrence hm hp]
      field_simp [hm.ne']
      ring

end GLZ.GammaExpectation
