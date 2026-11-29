module

public import GLZ.GammaCenteredBounds

/-! Expectations of functions of the Gamma variable divided by its mean. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

def UnitIntegrable (m : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t => density m t*f (t/m)) (Ioi 0)

noncomputable def unitAverage (m : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), density m t*f (t/m)

theorem UnitIntegrable.add {m : ℝ} {f g : ℝ → ℝ}
    (hf : UnitIntegrable m f) (hg : UnitIntegrable m g) :
    UnitIntegrable m (fun u => f u+g u) := by
  unfold UnitIntegrable at hf hg ⊢
  apply (hf.add hg).congr
  exact ae_of_all _ (fun t => by
    change density m t*f (t/m)+density m t*g (t/m) = density m t*(f (t/m)+g (t/m))
    rw [mul_add])

theorem UnitIntegrable.sub {m : ℝ} {f g : ℝ → ℝ}
    (hf : UnitIntegrable m f) (hg : UnitIntegrable m g) :
    UnitIntegrable m (fun u => f u-g u) := by
  unfold UnitIntegrable at hf hg ⊢
  apply (hf.sub hg).congr
  exact ae_of_all _ (fun t => by
    change density m t*f (t/m)-density m t*g (t/m) = density m t*(f (t/m)-g (t/m))
    rw [mul_sub])

theorem UnitIntegrable.const_mul {m : ℝ} {f : ℝ → ℝ} (hf : UnitIntegrable m f) (c : ℝ) :
    UnitIntegrable m (fun u => c*f u) := by
  unfold UnitIntegrable at *
  apply (hf.const_mul c).congr
  exact ae_of_all _ (fun t => by ring)

theorem unitAverage_add {m : ℝ} {f g : ℝ → ℝ} (hf : UnitIntegrable m f) (hg : UnitIntegrable m g) :
    unitAverage m (fun u => f u+g u) = unitAverage m f+unitAverage m g := by
  simp only [unitAverage,mul_add,integral_add hf hg]

theorem unitAverage_sub {m : ℝ} {f g : ℝ → ℝ} (hf : UnitIntegrable m f) (hg : UnitIntegrable m g) :
    unitAverage m (fun u => f u-g u) = unitAverage m f-unitAverage m g := by
  simp only [unitAverage,mul_sub,integral_sub hf hg]

theorem unitAverage_const_mul (m c : ℝ) (f : ℝ → ℝ) :
    unitAverage m (fun u => c*f u) = c*unitAverage m f := by
  unfold unitAverage
  simp_rw [mul_left_comm (density m _),integral_const_mul]

theorem unitAverage_congr {m : ℝ} (hm : 0 < m) {f g : ℝ → ℝ}
    (h : ∀ u > 0, f u = g u) : unitAverage m f = unitAverage m g := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change density m t*f (t/m) = density m t*g (t/m)
  rw [h (t/m) (div_pos ht hm)]

theorem unitAverage_mono {m : ℝ} (hm : 0 < m) {f g : ℝ → ℝ}
    (hf : UnitIntegrable m f) (hg : UnitIntegrable m g) (h : ∀ u > 0, f u ≤ g u) :
    unitAverage m f ≤ unitAverage m g := by
  apply setIntegral_mono_on hf hg measurableSet_Ioi
  intro t ht
  exact mul_le_mul_of_nonneg_left (h _ (div_pos ht hm)) (density_nonneg hm ht)

theorem UnitIntegrable.of_bound {m : ℝ} (hm : 0 < m) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : UnitIntegrable m g)
    (h : ∀ u > 0, |f u| ≤ g u) : UnitIntegrable m f := by
  have c : ContinuousOn (density m) (Ioi (0:ℝ)) := by
    unfold density
    fun_prop (disch := intro t ht; exact (show (0:ℝ) < t from ht).ne')
  have f₀ : ContinuousOn (fun t : ℝ => f (t/m)) (Ioi 0) :=
    hf.comp ((continuous_id.div_const m).continuousOn) (fun _ ht => div_pos ht hm)
  apply hg.mono' ((c.mul f₀).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change ‖density m t*f (t/m)‖ ≤ density m t*g (t/m)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg hm ht)]
  exact mul_le_mul_of_nonneg_left (h _ (div_pos ht hm)) (density_nonneg hm ht)

theorem abs_unitAverage_le {m : ℝ} (hm : 0 < m) {f g : ℝ → ℝ}
    (hg : UnitIntegrable m g) (h : ∀ u > 0, |f u| ≤ g u) :
    |unitAverage m f| ≤ unitAverage m g := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hg
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_nonneg hm ht)]
  exact mul_le_mul_of_nonneg_left (h _ (div_pos ht hm)) (density_nonneg hm ht)

theorem unitIntegrable_power {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    UnitIntegrable m (fun u => u^p) := unit_power_integrable hm hp

theorem unitAverage_power {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    unitAverage m (fun u => u^p) = unitMoment m p := integral_unit_power hm hp

theorem unitIntegrable_centeredSq {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    UnitIntegrable m (fun u => u^p*(u-1)^2) := by
  simpa only [UnitIntegrable,← mul_assoc] using unit_centered_two_integrable hm hp

theorem unitAverage_centeredSq_le {m p : ℝ} (hm : 401 ≤ m) (hp : p ∈ Icc (-3:ℝ) 2) :
    unitAverage m (fun u => u^p*(u-1)^2) ≤ (21/20)/m := by
  simpa only [unitAverage,← mul_assoc] using integral_unit_centered_two_le hm hp

theorem unitIntegrable_centeredFourth {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    UnitIntegrable m (fun u => u^p*(u-1)^4) := by
  simpa only [UnitIntegrable,← mul_assoc] using (unit_centered_four hm hp).1

end GLZ.GammaExpectation
