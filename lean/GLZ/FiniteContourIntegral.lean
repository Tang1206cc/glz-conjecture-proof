module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Rotating a finite symmetric segment of an entire integrand only
adds the two straight connectors. -/

@[expose] public section

namespace GLZ

open Complex Set MeasureTheory

private theorem integral_affine_primitive {F P : ℂ → ℂ} (hP : ∀ z, HasDerivAt P (F z) z)
    (c v : ℂ) (a b : ℝ) (hF : Continuous F) :
    (∫ t in a..b, v*F (c+v*(t:ℂ))) = P (c+v*(b:ℂ))-P (c+v*(a:ℂ)) := by
  have h (t : ℝ) : HasDerivAt (fun x : ℝ => P (c+v*(x:ℂ))) (v*F (c+v*(t:ℂ))) t := by
    have k := ((hasDerivAt_id t).ofReal_comp.const_mul v).const_add c
    have d := (hP (c+v*(t:ℂ))).comp t k
    simpa only [Function.comp_def,id_eq,ofReal_one,mul_one,mul_comm (F (c+v*(t:ℂ)))] using d
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous (fun t : ℝ => v*F (c+v*(t:ℂ)))).intervalIntegrable _ _)

theorem norm_finite_symmetric_rotation_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {d M : ℝ}
    (hd : 0 ≤ d) {v : ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, let w := (d:ℂ)*((1-(t:ℂ))+(t:ℂ)*v)
      ‖F w‖ ≤ M ∧ ‖F (-w)‖ ≤ M) :
    ‖(∫ t in -d..d, F (t:ℂ))-v*(∫ t in -d..d, F (v*(t:ℂ)))‖ ≤ 2*d*‖v-1‖*M := by
  obtain ⟨P,hP⟩ := hF.isExactOn_univ
  have D (z : ℂ) : HasDerivAt P (F z) z := hP z (mem_univ _)
  let s := (d:ℂ)*(v-1)
  let A := ∫ t in (0:ℝ)..1, s*F ((d:ℂ)+s*(t:ℂ))
  let B := ∫ t in (0:ℝ)..1, (-s)*F (-(d:ℂ)+(-s)*(t:ℂ))
  have J : (∫ t in -d..d, F (t:ℂ)) = P (d:ℂ)-P (-(d:ℂ)) := by
    simpa only [one_mul,zero_add,ofReal_neg] using integral_affine_primitive D 0 1 (-d) d hF.continuous
  have K : v*(∫ t in -d..d, F (v*(t:ℂ))) = P (v*(d:ℂ))-P (-(v*(d:ℂ))) := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [zero_add,ofReal_neg,mul_neg] using integral_affine_primitive D 0 v (-d) d hF.continuous
  have e : (d:ℂ)+s = v*(d:ℂ) := by unfold s; ring
  have a : A = P (v*(d:ℂ))-P (d:ℂ) := by
    have k := integral_affine_primitive D (d:ℂ) s 0 1 hF.continuous
    simpa only [A,ofReal_one,ofReal_zero,mul_one,mul_zero,add_zero,e] using k
  have b : B = P (-(v*(d:ℂ)))-P (-(d:ℂ)) := by
    have k := integral_affine_primitive D (-(d:ℂ)) (-s) 0 1 hF.continuous
    simpa only [B,ofReal_one,ofReal_zero,mul_one,mul_zero,add_zero,← neg_add,e] using k
  have ee (t : ℝ) : (d:ℂ)+s*(t:ℂ) = (d:ℂ)*((1-(t:ℂ))+(t:ℂ)*v) := by unfold s; ring
  have S : ‖s‖ = d*‖v-1‖ := by unfold s; rw [norm_mul,norm_real,Real.norm_of_nonneg hd]
  have A₀ : ‖A‖ ≤ ‖s‖*M := by
    unfold A
    have x := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => s*F ((d:ℂ)+s*(t:ℂ))) (C := ‖s‖*M) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul,ee]
        exact mul_le_mul_of_nonneg_left (h t (Ioc_subset_Icc_self ht)).1 (norm_nonneg _))
    simpa only [sub_zero,abs_one,mul_one] using x
  have B₀ : ‖B‖ ≤ ‖s‖*M := by
    unfold B
    have x := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => (-s)*F (-(d:ℂ)+(-s)*(t:ℂ))) (C := ‖s‖*M) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        rw [norm_mul,norm_neg,neg_mul,← neg_add,ee]
        exact mul_le_mul_of_nonneg_left (h t (Ioc_subset_Icc_self ht)).2 (norm_nonneg _))
    simpa only [sub_zero,abs_one,mul_one] using x
  have E : (∫ t in -d..d, F (t:ℂ))-v*(∫ t in -d..d, F (v*(t:ℂ))) = B-A := by
    rw [J,K,a,b]
    ring
  rw [E]
  exact (norm_sub_le _ _).trans ((add_le_add B₀ A₀).trans_eq (by rw [S]; ring))

end GLZ
