module

public import GLZ.GammaLaplace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Gamma moment and exponential tail identities used in both spectral
axis estimates. The density is for shape m and rate one. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

noncomputable def density (m t : ℝ) : ℝ :=
  t^(m-1)*Real.exp (-t)/Real.Gamma m

theorem density_nonneg {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    0 ≤ density m t :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
    (Real.Gamma_pos_of_pos hm).le

private theorem density_mul_eq (m u s : ℝ) {t : ℝ} (ht : 0 < t) :
    density m t*(t^u*Real.exp (s*t)) =
      (Real.Gamma m)⁻¹*(t^(m+u-1)*Real.exp (-(1-s)*t)) := by
  unfold density
  rw [show m+u-1 = (m-1)+u by ring, Real.rpow_add ht,
    show -(1-s)*t = -t+s*t by ring, Real.exp_add, div_eq_mul_inv]
  ring

theorem density_mul_integrable {m u s : ℝ} (hm : 0 < m+u) (hs : s < 1) :
    IntegrableOn (fun t => density m t*(t^u*Real.exp (s*t))) (Ioi 0) := by
  have h := (GammaLaplace.gamma_majorant hm (sub_pos.mpr hs)).const_mul (Real.Gamma m)⁻¹
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
  exact (density_mul_eq m u s ht).symm

/-- Exact mixed power and exponential moment. -/
theorem integral_power_exp {m u s : ℝ} (hm : 0 < m+u) (hs : s < 1) :
    (∫ t in Ioi (0:ℝ), density m t*(t^u*Real.exp (s*t))) =
      (1-s)⁻¹^(m+u)*Real.Gamma (m+u)/Real.Gamma m := by
  have eq : (fun t => density m t*(t^u*Real.exp (s*t))) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => (Real.Gamma m)⁻¹*(t^(m+u-1)*Real.exp (-(1-s)*t))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => density_mul_eq m u s ht
  rw [integral_congr_ae eq, integral_const_mul]
  simp_rw [neg_mul]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hm (sub_pos.mpr hs), one_div, div_eq_mul_inv]
  ring

theorem integral_density {m : ℝ} (hm : 0 < m) :
    (∫ t in Ioi (0:ℝ), density m t) = 1 := by
  simpa [show 0 < m+0 by simpa using hm, (Real.Gamma_pos_of_pos hm).ne'] using
    (integral_power_exp (m := m) (u := 0) (s := 0) (by linarith) (by norm_num))

theorem integral_exp {m s : ℝ} (hm : 0 < m) (hs : s < 1) :
    (∫ t in Ioi (0:ℝ), density m t*Real.exp (s*t)) = (1-s)⁻¹^m := by
  have h := integral_power_exp (m := m) (u := 0) (s := s) (by simpa using hm) hs
  simpa [mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hm).ne'] using h

theorem integral_power {m u : ℝ} (hm : 0 < m+u) :
    (∫ t in Ioi (0:ℝ), density m t*t^u) = Real.Gamma (m+u)/Real.Gamma m := by
  simpa using (integral_power_exp (m := m) (u := u) (s := 0) hm (by norm_num : (0:ℝ) < 1))

/-- Exponential comparison for the lower tail of the Gamma density. -/
theorem lower_tail_le {m L rate : ℝ} (hm : 0 < m) (hrate : 0 ≤ rate) :
    (∫ t in Ioc (0:ℝ) L, density m t) ≤
      Real.exp (rate*L)*(1+rate)⁻¹^m := by
  have I : IntegrableOn (density m) (Ioi 0) := by
    simpa using (density_mul_integrable (m := m) (u := 0) (s := 0) (by linarith) (by norm_num))
  have J : IntegrableOn (fun t => density m t*Real.exp (-rate*t)) (Ioi 0) := by
    simpa using (density_mul_integrable (m := m) (u := 0) (s := -rate) (by linarith) (by linarith))
  have sub : Ioc 0 L ⊆ Ioi 0 := Ioc_subset_Ioi_self
  let g (t : ℝ) := Real.exp (rate*L)*(density m t*Real.exp (-rate*t))
  have Jg : IntegrableOn g (Ioi 0) := J.const_mul _
  calc
    _ ≤ ∫ t in Ioc (0:ℝ) L, g t := by
      apply setIntegral_mono_on (I.mono_set sub) (Jg.mono_set sub) measurableSet_Ioc
      intro t ht
      have ht' : t ∈ Ioc (0:ℝ) L := ht
      have e : 1 ≤ Real.exp (rate*L)*Real.exp (-rate*t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [mul_le_mul_of_nonneg_left ht'.2 hrate]
      dsimp only [g]
      rw [mul_left_comm]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left e (density_nonneg hm ht'.1)
    _ ≤ ∫ t in Ioi (0:ℝ), g t := by
      apply setIntegral_mono_set Jg _ (ae_of_all _ (fun _ hx => sub hx))
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (density_nonneg hm ht) (Real.exp_pos _).le)
    _ = _ := by
      dsimp only [g]
      rw [integral_const_mul, integral_exp hm (by linarith : -rate < 1), sub_neg_eq_add]

end GLZ.GammaExpectation
