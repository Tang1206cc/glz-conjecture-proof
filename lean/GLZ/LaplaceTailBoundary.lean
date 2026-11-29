module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration by parts gives a convergent representation of a
Laplace tail on the imaginary boundary. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex Filter MeasureTheory
open scoped Topology

noncomputable def laplaceTailWeight (v a : ℝ → ℝ) (x : ℝ) : ℝ := a x/(v x)^2

noncomputable def laplaceTailBoundary (S v a : ℝ → ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-w*(S 1:ℂ))/(w*(v 1:ℂ))-
    w⁻¹*(∫ u in Ioi (1:ℝ), (laplaceTailWeight v a u:ℂ)*Complex.exp (-w*(S u:ℂ)))

theorem laplaceTailWeight_integral {v a : ℝ → ℝ}
    (dv : ∀ x : ℝ, 1 ≤ x → HasDerivAt v (a x) x)
    (vp : ∀ x : ℝ, 1 ≤ x → 0 < v x) (ap : ∀ x : ℝ, 1 ≤ x → 0 ≤ a x)
    (vl : Tendsto v atTop atTop) :
    IntegrableOn (laplaceTailWeight v a) (Ioi 1) ∧
      (∫ x in Ioi (1:ℝ), laplaceTailWeight v a x) = (v 1)⁻¹ := by
  let W := laplaceTailWeight v a
  have D (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : HasDerivAt (fun u => (v u)⁻¹) (-W x) x := by
    have h := (dv x hx).inv (vp x hx).ne'
    change HasDerivAt (v⁻¹) (-W x) x
    simpa only [W,laplaceTailWeight,neg_div] using h
  have P (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : -W x ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (ap x (mem_Ioi.mp hx).le) (sq_nonneg _))
  have L := tendsto_inv_atTop_zero.comp vl
  have I := integrableOn_Ioi_deriv_of_nonpos' D P L
  have E := integral_Ioi_of_hasDerivAt_of_nonpos' D P L
  rw [integral_neg,zero_sub,neg_inj] at E
  exact ⟨integrable_neg_iff.mp I,E⟩

theorem laplaceTailBoundary_eq_integral {S v a : ℝ → ℝ} {w : ℂ} (hw : 0 ≤ w.re) (wn : w ≠ 0)
    (ds : ∀ x : ℝ, 1 ≤ x → HasDerivAt S (v x) x)
    (dv : ∀ x : ℝ, 1 ≤ x → HasDerivAt v (a x) x)
    (sp : ∀ x : ℝ, 1 ≤ x → 0 ≤ S x) (vp : ∀ x : ℝ, 1 ≤ x → 0 < v x)
    (ap : ∀ x : ℝ, 1 ≤ x → 0 ≤ a x) (vl : Tendsto v atTop atTop)
    (ie : IntegrableOn (fun x : ℝ => Complex.exp (-w*(S x:ℂ))) (Ioi 1)) :
    (∫ x in Ioi (1:ℝ), Complex.exp (-w*(S x:ℂ))) = laplaceTailBoundary S v a w := by
  let W := laplaceTailWeight v a
  let E (x : ℝ) := Complex.exp (-w*(S x:ℂ))
  let F (x : ℝ) := -w⁻¹*((v x:ℂ)⁻¹)*E x
  let J (x : ℝ) := (W x:ℂ)*E x
  have d (x : ℝ) (hx : x ∈ Ici (1:ℝ)) : HasDerivAt F (E x+w⁻¹*J x) x := by
    have D := (((dv x hx).ofReal_comp).inv (ofReal_ne_zero.mpr (vp x hx).ne')).const_mul (-w⁻¹)
    have H := D.mul (((ds x hx).ofReal_comp.const_mul (-w)).cexp)
    change HasDerivAt F _ x at H
    convert H using 1
    simp only [E,J,W,laplaceTailWeight,ofReal_div,ofReal_pow,Pi.inv_apply]
    field_simp [wn,ofReal_ne_zero.mpr (vp x hx).ne'] <;> ring
  have nE (x : ℝ) (hx : 1 ≤ x) : ‖E x‖ ≤ 1 := by
    unfold E
    rw [norm_exp,Real.exp_le_one_iff,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (sp x hx)
  have L : Tendsto F atTop (𝓝 0) := by
    have p := (tendsto_const_nhds (x := ‖w‖⁻¹)).mul (tendsto_inv_atTop_zero.comp vl)
    have B : ∀ᶠ x : ℝ in atTop, ‖F x‖ ≤ ‖w‖⁻¹*(v x)⁻¹ := by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      unfold F
      rw [norm_mul,norm_mul,norm_neg,norm_inv,norm_inv,norm_real,Real.norm_of_nonneg (vp x hx).le]
      exact mul_le_of_le_one_right
        (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (vp x hx).le)) (nE x hx)
    apply squeeze_zero_norm' B
    simpa only [mul_zero,Function.comp_apply] using p
  have iW := (laplaceTailWeight_integral dv vp ap vl).1
  have eM : AEStronglyMeasurable E (volume.restrict (Ioi (1:ℝ))) := by
    have c : ContinuousOn E (Ioi (1:ℝ)) := by
      intro x hx
      exact (((ds x (mem_Ioi.mp hx).le).ofReal_comp.const_mul (-w)).cexp).continuousAt.continuousWithinAt
    exact c.aestronglyMeasurable measurableSet_Ioi
  have iJ : IntegrableOn J (Ioi 1) := by
    apply iW.mono' (continuous_ofReal.comp_aestronglyMeasurable iW.aestronglyMeasurable |>.mul eM)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with x hx
    have h : 1 ≤ x := (mem_Ioi.mp hx).le
    have wp : 0 ≤ W x := div_nonneg (ap x h) (sq_nonneg _)
    change ‖(W x:ℂ)*E x‖ ≤ W x
    rw [norm_mul,norm_real,Real.norm_of_nonneg wp]
    exact mul_le_of_le_one_right wp (nE x h)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' d (ie.add (iJ.const_mul w⁻¹)) L
  rw [integral_add ie (iJ.const_mul w⁻¹),integral_const_mul,zero_sub] at e
  change (∫ x in Ioi (1:ℝ), E x) = E 1/(w*(v 1:ℂ))-w⁻¹*(∫ x in Ioi (1:ℝ), J x)
  have f : -F 1 = E 1/(w*(v 1:ℂ)) := by
    unfold F
    field_simp [wn,ofReal_ne_zero.mpr (vp 1 le_rfl).ne'] <;> ring
  rw [← f]
  linear_combination e

private noncomputable def laplaceTailIntegrand (S v a : ℝ → ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  (laplaceTailWeight v a u:ℂ)*Complex.exp (-w*(S u:ℂ))

private theorem laplaceTailIntegrand_measurable {S v a : ℝ → ℝ} (cS : ContinuousOn S (Ioi 1))
    (iW : IntegrableOn (laplaceTailWeight v a) (Ioi 1)) (w : ℂ) :
    AEStronglyMeasurable (laplaceTailIntegrand S v a w) (volume.restrict (Ioi 1)) := by
  have c : ContinuousOn (fun u : ℝ => Complex.exp (-w*(S u:ℂ))) (Ioi 1) :=
    ((continuousOn_const.mul (continuous_ofReal.comp_continuousOn cS)).cexp)
  exact (continuous_ofReal.comp_aestronglyMeasurable iW.aestronglyMeasurable).mul
    (c.aestronglyMeasurable measurableSet_Ioi)

private theorem norm_laplaceTailIntegrand_le {S v a : ℝ → ℝ} {w : ℂ} (hw : 0 ≤ w.re) {u : ℝ}
    (sp : 0 ≤ S u) (ap : 0 ≤ a u) :
    ‖laplaceTailIntegrand S v a w u‖ ≤ laplaceTailWeight v a u := by
  have p : 0 ≤ laplaceTailWeight v a u := div_nonneg ap (sq_nonneg _)
  unfold laplaceTailIntegrand
  rw [norm_mul,norm_real,Real.norm_of_nonneg p,norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,
    mul_zero,sub_zero]
  exact mul_le_of_le_one_right p (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) sp))

theorem laplaceTailBoundary_continuousOn {S v a : ℝ → ℝ}
    (cS : ContinuousOn S (Ioi 1)) (sp : ∀ u ∈ Ioi 1, 0 ≤ S u)
    (ap : ∀ u ∈ Ioi 1, 0 ≤ a u) (v₁ : v 1 ≠ 0)
    (iW : IntegrableOn (laplaceTailWeight v a) (Ioi 1)) :
    ContinuousOn (laplaceTailBoundary S v a) ({w : ℂ | 0 ≤ w.re} \ {0}) := by
  let U : Set ℂ := {w : ℂ | 0 ≤ w.re} \ {0}
  let J := laplaceTailIntegrand S v a
  have cJ : ContinuousOn (fun w : ℂ => ∫ u in Ioi (1:ℝ), J w u) U := by
    intro w hw
    apply tendsto_integral_filter_of_dominated_convergence (laplaceTailWeight v a)
    · exact Eventually.of_forall (laplaceTailIntegrand_measurable cS iW)
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with u hu
      exact norm_laplaceTailIntegrand_le hz.1 (sp u hu) (ap u hu)
    · exact iW
    · apply Eventually.of_forall
      intro u
      have K : Continuous (fun z : ℂ => J z u) := by unfold J laplaceTailIntegrand; fun_prop
      exact K.continuousAt.continuousWithinAt
  intro w hw
  have wn : w ≠ 0 := fun e => hw.2 (mem_singleton_iff.mpr e)
  have c : ContinuousAt (fun z : ℂ => Complex.exp (-z*(S 1:ℂ))/(z*(v 1:ℂ))) w :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero wn (ofReal_ne_zero.mpr v₁))
  exact c.continuousWithinAt.sub ((continuousWithinAt_id.inv₀ wn).mul (cJ w hw))

theorem norm_laplaceTailBoundary_le {S v a : ℝ → ℝ} {w : ℂ} (hw : 0 ≤ w.re) (wn : w ≠ 0)
    (sp : ∀ u : ℝ, 1 ≤ u → 0 ≤ S u)
    (vp : 0 < v 1) (ap : ∀ u ∈ Ioi 1, 0 ≤ a u)
    (iW : IntegrableOn (laplaceTailWeight v a) (Ioi 1))
    (mW : (∫ u in Ioi (1:ℝ), laplaceTailWeight v a u) = (v 1)⁻¹) :
    ‖laplaceTailBoundary S v a w‖ ≤ 2/(‖w‖*v 1) := by
  let J := laplaceTailIntegrand S v a w
  have iJ : ‖∫ u in Ioi (1:ℝ), J u‖ ≤ (v 1)⁻¹ := by
    rw [← mW]
    apply norm_integral_le_of_norm_le iW
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with u hu
    exact norm_laplaceTailIntegrand_le hw (sp u (mem_Ioi.mp hu).le) (ap u hu)
  have E : ‖Complex.exp (-w*(S 1:ℂ))‖ ≤ 1 := by
    rw [norm_exp,Real.exp_le_one_iff,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (sp 1 le_rfl)
  have nz : 0 < ‖w‖ := norm_pos_iff.mpr wn
  apply (norm_sub_le _ _).trans
  change ‖Complex.exp (-w*(S 1:ℂ))/(w*(v 1:ℂ))‖+‖w⁻¹*(∫ u in Ioi (1:ℝ), J u)‖ ≤ _
  rw [norm_div,norm_mul w,norm_real,Real.norm_of_nonneg vp.le,norm_mul,norm_inv]
  calc
    _ ≤ 1/(‖w‖*v 1)+‖w‖⁻¹*(v 1)⁻¹ :=
      add_le_add (div_le_div_of_nonneg_right E (by positivity)) (mul_le_mul_of_nonneg_left iJ (by positivity))
    _ = _ := by field_simp [nz.ne',vp.ne'] <;> ring

end GLZ.WaveNodes
