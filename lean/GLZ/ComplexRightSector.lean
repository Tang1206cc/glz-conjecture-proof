module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Projections on a symmetric right-half-plane sector are preserved by
positive weighting and integration. -/

@[expose] public section

namespace GLZ

open Complex Set Filter MeasureTheory

def InRightSector (k : ℝ) (z : ℂ) : Prop := 0 ≤ z.re ∧ |z.im| ≤ k*z.re

theorem InRightSector.zero (k : ℝ) : InRightSector k 0 := by simp [InRightSector]

theorem InRightSector.add {k : ℝ} {z w : ℂ} (hz : InRightSector k z) (hw : InRightSector k w) :
    InRightSector k (z+w) := by
  refine ⟨by rw [add_re]; exact add_nonneg hz.1 hw.1,?_⟩
  rw [add_im,add_re,mul_add]
  exact (abs_add_le _ _).trans (add_le_add hz.2 hw.2)

theorem InRightSector.real_mul {k s : ℝ} {z : ℂ} (hz : InRightSector k z) (hs : 0 ≤ s) :
    InRightSector k ((s:ℂ)*z) := by
  unfold InRightSector
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero]
  refine ⟨mul_nonneg hs hz.1,?_⟩
  rw [abs_mul,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left hz.2 hs).trans_eq (by ring)

theorem InRightSector.inv {k : ℝ} {z : ℂ} (hz : InRightSector k z) :
    InRightSector k z⁻¹ := by
  have q : 0 ≤ normSq z := normSq_nonneg z
  refine ⟨by rw [inv_re]; exact div_nonneg hz.1 q,?_⟩
  rw [inv_re,inv_im,abs_div,abs_neg,abs_of_nonneg q,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hz.2 q

theorem InRightSector.isClosed (k : ℝ) : IsClosed {z : ℂ | InRightSector k z} :=
  (isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_im.abs (continuous_re.const_mul k))

theorem InRightSector.hasSum {k : ℝ} {f : ℕ → ℂ} {z : ℂ} (h : HasSum f z)
    (hf : ∀ n, InRightSector k (f n)) : InRightSector k z := by
  apply (InRightSector.isClosed k).mem_of_tendsto h
  filter_upwards [] with s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using InRightSector.zero k
  | @insert v s hs ih =>
    simpa only [Finset.sum_insert hs] using (hf v).add ih

theorem InRightSector.integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {k : ℝ}
    (iF : Integrable F μ) (hF : ∀ᵐ t ∂μ, InRightSector k (F t)) :
    InRightSector k (∫ t, F t ∂μ) := by
  have iR := reCLM.integrable_comp iF
  have iI := imCLM.integrable_comp iF
  have R := reCLM.integral_comp_comm iF
  have I := imCLM.integral_comp_comm iF
  simp only [reCLM_apply,imCLM_apply] at R I iR iI
  refine ⟨?_,?_⟩
  · rw [← R]
    exact integral_nonneg_of_ae (hF.mono fun _ h => h.1)
  · rw [← R,← I,← integral_const_mul]
    have B : |∫ t, (F t).im ∂μ| ≤ ∫ t, |(F t).im| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => (F t).im)
    exact B.trans (integral_mono_ae iI.abs (iR.const_mul k) (hF.mono fun _ h => h.2))

end GLZ
