module

public import GLZ.BinetPeriodicKernel
public import GLZ.GammaLaplace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Recover the ordinary Binet Laplace integral from the periodic
quadratic by reversing two absolutely convergent integrals. -/

@[expose] public section

namespace GLZ.Binet

open Complex MeasureTheory Set

theorem periodicWeight_measurable : Measurable periodicWeight := by
  have p : Continuous parabolicWeight := by unfold parabolicWeight; fun_prop
  exact p.measurable.comp measurable_fract

theorem periodicWeight_add_one (x : ℝ) : periodicWeight (x+1) = periodicWeight x := by
  unfold periodicWeight
  rw [show (1:ℝ) = ((1:ℤ):ℝ) by norm_num,Int.fract_add_intCast]

private theorem exp_halfline_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => Real.exp (-t*x)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) 0

private theorem periodicLaplace_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => periodicWeight x*Real.exp (-t*x)) (Ioi 0) := by
  apply ((exp_halfline_integrable ht).const_mul (1/8:ℝ)).mono'
    (periodicWeight_measurable.mul (by fun_prop)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖periodicWeight x*Real.exp (-t*x)‖ ≤ (1/8:ℝ)*Real.exp (-t*x)
  rw [Real.norm_of_nonneg (mul_nonneg (periodicWeight_bounds x).1 (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (periodicWeight_bounds x).2 (Real.exp_pos _).le

theorem periodicWeight_laplace {t : ℝ} (ht : 0 < t) :
    t*(∫ x in Ioi (0:ℝ), periodicWeight x*Real.exp (-t*x)) = kernel t/t := by
  let f (x : ℝ) := periodicWeight x*Real.exp (-t*x)
  let H := ∫ x in Ioi (0:ℝ), f x
  have i : IntegrableOn f (Ioi 0) := periodicLaplace_integrable ht
  have hI : (∫ x in Ioc (0:ℝ) 1, f x) =
      ∫ x in (0:ℝ)..1, parabolicWeight x*Real.exp (-t*x) := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change parabolicWeight (Int.fract x)*Real.exp (-t*x) = _
    rw [Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩]
  have hT : (∫ x in Ioi (1:ℝ), f x) = Real.exp (-t)*H := by
    let T : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight 1
    have p : MeasurePreserving T volume volume := measurePreserving_add_right volume 1
    have pre : T ⁻¹' Ioi (1:ℝ) = Ioi 0 := by
      ext x
      change 1 < x+1 ↔ 0 < x
      constructor <;> intro h <;> linarith only [h]
    have a := p.setIntegral_preimage_emb T.measurableEmbedding f (Ioi (1:ℝ))
    rw [pre] at a
    rw [← a,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    change f (x+1) = Real.exp (-t)*f x
    unfold f
    rw [periodicWeight_add_one,show -t*(x+1) = -t+(-t*x) by ring,Real.exp_add]
    ring
  have split : H = (∫ x in Ioc (0:ℝ) 1, f x)+(∫ x in Ioi (1:ℝ), f x) := by
    unfold H
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [hI,hT] at split
  have ep : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have H' : t*H = kernel t/t := by
    have dif : (1-Real.exp (-t))*H = ∫ x in (0:ℝ)..1, parabolicWeight x*Real.exp (-t*x) := by
      linear_combination split
    have eq := parabolicWeight_laplace ht
    rw [← dif] at eq
    apply mul_left_cancel₀ (sub_pos.mpr ep).ne'
    rw [← mul_div_assoc]
    linear_combination eq
  exact H'

noncomputable def rationalBinet (z : ℂ) : ℂ :=
  ∫ x in Ioi (0:ℝ), (periodicWeight x:ℂ)/(z+(x:ℂ))^2

private theorem two_transform {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)*Complex.exp (-z*(t:ℂ))) = 1/z^2 := by
  have A := GammaLaplace.transform_eq (m := 2) (by norm_num) hz
  unfold GammaLaplace.transform GammaLaplace.kernel at A
  have G : Complex.Gamma 2 = 1 := by
    simpa [Nat.factorial] using Complex.Gamma_nat_eq_factorial 1
  norm_num [Complex.cpow_two,Complex.cpow_one,G,inv_pow,one_div] at A ⊢
  exact A

theorem rationalBinet_eq_moment {z : ℂ} (hz : 0 < z.re) :
    rationalBinet z = moment 0 z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (t x : ℝ) := (periodicWeight x:ℂ)*
    ((t:ℂ)*Complex.exp (-(z+(x:ℂ))*(t:ℂ)))
  have fM : Measurable (Function.uncurry F) := by
    have h : Measurable (fun p : ℝ × ℝ => (periodicWeight p.2:ℂ)) :=
      continuous_ofReal.measurable.comp (periodicWeight_measurable.comp measurable_snd)
    exact h.mul (by fun_prop)
  have fN {t x : ℝ} (ht : 0 < t) :
      ‖F t x‖ = periodicWeight x*(t*Real.exp (-z.re*t))*Real.exp (-t*x) := by
    unfold F
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (periodicWeight_bounds x).1,Real.norm_of_nonneg ht.le,Complex.norm_exp]
    simp only [mul_re,add_re,neg_re,neg_im,ofReal_re,ofReal_im,mul_zero,sub_zero]
    rw [show -(z.re+x)*t = -z.re*t+(-t*x) by ring,Real.exp_add]
    ring
  have fT {t : ℝ} (ht : 0 < t) :
      Integrable (F t) μ := by
    have H : Measurable (F t) := by
      exact fM.comp (measurable_const.prodMk measurable_id)
    apply ((exp_halfline_integrable ht).const_mul ((1/8)*(t*Real.exp (-z.re*t)))).mono'
      H.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [fN ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (periodicWeight_bounds x).2
      (by positivity)) (Real.exp_pos _).le
  have fI : Integrable (Function.uncurry F) (μ.prod μ) := by
    apply (integrable_prod_iff fM.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => fT ht),?_⟩
    apply ((exp_halfline_integrable hz).const_mul (1/8:ℝ)).mono'
      fM.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi]
      with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc
      _ ≤ ∫ x, ((1/8)*(t*Real.exp (-z.re*t)))*Real.exp (-t*x) ∂μ := by
        apply integral_mono (fT ht).norm ((exp_halfline_integrable ht).const_mul _)
        intro x
        change ‖F t x‖ ≤ ((1/8)*(t*Real.exp (-z.re*t)))*Real.exp (-t*x)
        rw [fN ht]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (periodicWeight_bounds x).2 (by positivity)) (Real.exp_pos _).le
      _ = _ := by
        change (∫ x in Ioi (0:ℝ), _ ) = _
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos ht)]
        simp only [mul_zero,Real.exp_zero]
        field_simp [ht.ne'] <;> ring
  have FT {t : ℝ} (ht : 0 < t) :
      (∫ x, F t x ∂μ) = integrand 0 z t := by
    have e (x : ℝ) : F t x =
        Complex.exp (-z*(t:ℂ))*((t:ℂ)*((periodicWeight x*Real.exp (-t*x):ℝ):ℂ)) := by
      unfold F
      rw [show -(z+(x:ℂ))*(t:ℂ) = -z*(t:ℂ)+((-t*x:ℝ):ℂ) by push_cast; ring,
        Complex.exp_add,← Complex.ofReal_exp,ofReal_mul]
      ring
    simp_rw [e]
    have casted : (∫ x, ((periodicWeight x*Real.exp (-t*x):ℝ):ℂ) ∂μ) =
        ((∫ x, periodicWeight x*Real.exp (-t*x) ∂μ):ℝ) :=
      integral_ofReal (𝕜 := ℂ)
    have L : t*(∫ x, periodicWeight x*Real.exp (-t*x) ∂μ) = kernel t/t :=
      periodicWeight_laplace ht
    rw [integral_const_mul,integral_const_mul,casted,← ofReal_mul,L]
    simp only [integrand,density,pow_zero,mul_one,one_mul,mul_comm]
  have FX (x : ℝ) (hx : 0 < x) :
      (∫ t, F t x ∂μ) = (periodicWeight x:ℂ)/(z+(x:ℂ))^2 := by
    have h : 0 < (z+(x:ℂ)).re := by simp only [add_re,ofReal_re]; positivity
    unfold F
    rw [integral_const_mul,two_transform h,mul_one_div]
  unfold rationalBinet moment
  calc
    _ = ∫ x, ∫ t, F t x ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi]
        with x hx using (FX x hx).symm
    _ = ∫ t, ∫ x, F t x ∂μ ∂μ := (integral_integral_swap fI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi]
        with t ht using FT ht

end GLZ.Binet
