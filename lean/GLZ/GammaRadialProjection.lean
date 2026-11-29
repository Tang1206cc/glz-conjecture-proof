module

public import GLZ.GammaRadialTail
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A local lower projection and an inverse-square envelope imply a
global Gamma-weighted lower projection. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set Complex MeasureTheory Filter

theorem gammaRadial_inverse_two_weight_integrable {m ρ : ℝ} (hm : 2 < m) (hρ : 0 < ρ) :
    IntegrableOn (fun t => gammaRadialWeight m ρ t*(1+t^(-2:ℝ))) (Ioi 0) := by
  have W := gammaRadialWeight_integrable (zero_lt_two.trans hm) hρ
  have Q := gammaRadialWeight_integrable (sub_pos.mpr hm) hρ
  apply (W.add Q).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change gammaRadialWeight m ρ t+gammaRadialWeight (m-2) ρ t = _
  rw [mul_add,mul_one,gammaRadial_inverse_two_kernel (show 0 < t from ht)]

theorem gammaRadial_projection_lower_of_tail {m ρ a C T E : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (tp : 0 < T) (ha : 0 ≤ a) (hC : 0 ≤ C) {F : ℝ → ℂ} {V : ℝ → ℝ}
    (iF : IntegrableOn (fun t => (gammaRadialWeight m ρ t:ℂ)*F t) (Ioi 0))
    (iv : IntegrableOn (fun t => gammaRadialWeight m ρ t*V t) (Ioc 0 T))
    (hv : ∀ t ∈ Ioc (0:ℝ) T, 1 ≤ V t)
    (tail : (∫ t in Ioc (0:ℝ) T, gammaRadialWeight m ρ t*V t) ≤ E*gammaRadialMass m ρ)
    (lo : ∀ t ∈ Ioc (0:ℝ) T, ‖F t‖ ≤ C*V t)
    (hi : ∀ t ∈ Ioi T, a ≤ (F t).re) :
    let M := gammaRadialMass m ρ
    (a-(a+C)*E)*M ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*F t).re := by
  let M := gammaRadialMass m ρ
  let L := Ioc (0:ℝ) T
  let R := Ioi T
  let w := gammaRadialWeight m ρ
  let u (t : ℝ) := w t*(F t).re
  let v (t : ℝ) := w t*V t
  let P := ∫ t in L, v t
  let U := ∫ t in L, w t
  let J := ∫ t in R, w t
  have Ls : L ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have Rs : R ⊆ Ioi 0 := Ioi_subset_Ioi tp.le
  have w₀ {t : ℝ} (ht : 0 < t) : 0 ≤ w t := by
    unfold w gammaRadialWeight
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have iw : IntegrableOn w (Ioi 0) := gammaRadialWeight_integrable hm hρ
  have ir : IntegrableOn u (Ioi 0) := by
    have Q := Complex.reCLM.integrable_comp iF
    change Integrable u (volume.restrict (Ioi (0:ℝ)))
    simpa only [Complex.reCLM_apply,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,u,w] using Q
  have S : U+J = M := by
    unfold U J M L R
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (iw.mono_set Ls) (iw.mono_set Rs),
      Ioc_union_Ioi_eq_Ioi tp.le,integral_gammaRadialWeight hm hρ]
  have U₀ : U ≤ P := by
    apply setIntegral_mono_on (iw.mono_set Ls) iv measurableSet_Ioc
    exact fun t ht => le_mul_of_one_le_right (w₀ ht.1) (hv t ht)
  have P₀ : P ≤ E*M := tail
  have A : -C*P ≤ ∫ t in L, u t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (iv.const_mul _) (ir.mono_set Ls) measurableSet_Ioc
    intro t ht
    have E := (abs_le.mp ((abs_re_le_norm (F t)).trans (lo t ht))).1
    change -C*(w t*V t) ≤ w t*(F t).re
    rw [show -C*(w t*V t) = w t*(-(C*V t)) by ring]
    exact mul_le_mul_of_nonneg_left E (w₀ ht.1)
  have B : a*J ≤ ∫ t in R, u t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((iw.mono_set Rs).const_mul _) (ir.mono_set Rs) measurableSet_Ioi
    intro t ht
    unfold u
    calc
      _ = w t*a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hi t ht) (w₀ (Rs ht))
  have e : (∫ t in Ioi (0:ℝ), u t) = (∫ t in L, u t)+(∫ t in R, u t) := by
    unfold L R
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (ir.mono_set Ls) (ir.mono_set Rs),
      Ioc_union_Ioi_eq_Ioi tp.le]
  have Q : (∫ t in Ioi (0:ℝ), u t) = (∫ t in Ioi (0:ℝ), (w t:ℂ)*F t).re := by
    have h := Complex.reCLM.integral_comp_comm iF
    simpa only [u,w,Complex.reCLM_apply,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using h
  change (a-(a+C)*E)*M ≤ (∫ t in Ioi (0:ℝ), (w t:ℂ)*F t).re
  rw [← Q,e]
  have H := mul_le_mul_of_nonneg_left U₀ ha
  have K := mul_le_mul_of_nonneg_left P₀ (add_nonneg ha hC)
  have S' := congrArg (fun x : ℝ => a*x) S
  nlinarith only [S',H,K,A,B]

theorem gammaRadial_half_projection_lower {m ρ a C : ℝ} (hm : 2 < m) (hρ : 0 < ρ)
    (hρ₂ : ρ^2 ≤ (m-1)*(m-2)) (ha : 0 ≤ a) (hC : 0 ≤ C) {F : ℝ → ℂ}
    (iF : IntegrableOn (fun t => (gammaRadialWeight m ρ t:ℂ)*F t) (Ioi 0))
    (lo : ∀ t ∈ Ioc (0:ℝ) (m/(2*ρ)), ‖F t‖ ≤ C*(1+t^(-2:ℝ)))
    (hi : ∀ t ∈ Ioi (m/(2*ρ)), a ≤ (F t).re) :
    let M := gammaRadialMass m ρ
    (a-(a+C)*5*(7/8:ℝ)^m)*M ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*F t).re := by
  have mp := zero_lt_two.trans hm
  have tp : 0 < m/(2*ρ) := by positivity
  have iv := (gammaRadial_inverse_two_weight_integrable hm hρ).mono_set
    (show Ioc (0:ℝ) (m/(2*ρ)) ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have tail : (∫ t in Ioc (0:ℝ) (m/(2*ρ)), gammaRadialWeight m ρ t*(1+t^(-2:ℝ))) ≤
      (5*(7/8:ℝ)^m)*gammaRadialMass m ρ :=
    (gammaRadial_half_weighted_bound hm hρ hρ₂).trans_eq (by ring)
  have H := gammaRadial_projection_lower_of_tail mp hρ tp ha hC iF iv
    (fun t ht => le_add_of_nonneg_right (Real.rpow_nonneg ht.1.le _)) tail lo hi
  simpa only [← mul_assoc] using H

end GLZ.GammaExpectation
