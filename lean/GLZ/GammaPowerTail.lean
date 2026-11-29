module

public import GLZ.GammaExpectation

/-! An exponential lower-tail bound that also applies to negative
power weights of the Gamma variable. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

theorem lower_tail_power_le {m p L rate : ℝ} (hm : 0 < m) (hp : 0 < m+p)
    (hr : 0 ≤ rate) :
    (∫ t in Ioc (0:ℝ) L, density m t*t^p) ≤
      Real.exp (rate*L)*((1+rate)⁻¹^(m+p)*Real.Gamma (m+p)/Real.Gamma m) := by
  let f (t : ℝ) := density m t*t^p
  let g (t : ℝ) := density m t*(t^p*Real.exp (-rate*t))
  let h (t : ℝ) := Real.exp (rate*L)*g t
  have fi : IntegrableOn f (Ioi (0:ℝ)) := by
    simpa only [f,zero_mul,Real.exp_zero,mul_one] using
      (density_mul_integrable (s := 0) hp (by norm_num))
  have gi : IntegrableOn g (Ioi (0:ℝ)) := density_mul_integrable hp (by linarith)
  have hi : IntegrableOn h (Ioi (0:ℝ)) := gi.const_mul _
  have sub : Ioc 0 L ⊆ Ioi 0 := Ioc_subset_Ioi_self
  calc
    _ = ∫ t in Ioc (0:ℝ) L, f t := rfl
    _ ≤ ∫ t in Ioc (0:ℝ) L, h t := by
      apply setIntegral_mono_on (fi.mono_set sub) (hi.mono_set sub) measurableSet_Ioc
      intro t (ht : t ∈ Ioc 0 L)
      have e : 1 ≤ Real.exp (rate*L)*Real.exp (-rate*t) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left ht.2 hr]
      have p₀ : 0 ≤ f t := mul_nonneg (density_nonneg hm ht.1) (Real.rpow_nonneg ht.1.le _)
      exact (show f t ≤ f t*(Real.exp (rate*L)*Real.exp (-rate*t)) by
        exact le_mul_of_one_le_right p₀ e).trans_eq (by unfold f h g; ring)
    _ ≤ ∫ t in Ioi (0:ℝ), h t := by
      apply setIntegral_mono_set hi _ (ae_of_all _ (fun _ ht => sub ht))
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      unfold h g
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (density_nonneg hm ht) (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
    _ = _ := by
      unfold h g
      rw [integral_const_mul,integral_power_exp hp (show -rate < 1 by linarith)]
      ring_nf

end GLZ.GammaExpectation
