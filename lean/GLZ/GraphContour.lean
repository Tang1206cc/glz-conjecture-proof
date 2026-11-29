module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A graph contour can replace the real line when both horizontal
integrals converge and the vertical end integrals tend to zero. -/

@[expose] public section

namespace GLZ.Contours

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def graphPoint (h : ℝ → ℝ) (v : ℝ) : ℂ := (v:ℂ)+(h v:ℂ)*I

noncomputable def verticalJoin (F : ℂ → ℂ) (v h : ℝ) : ℂ :=
  (∫ y in h..0, F ((v:ℂ)+(y:ℂ)*I))*I

theorem norm_verticalJoin_le {F : ℂ → ℂ} {v h M : ℝ} (hh : h ≤ 0)
    (hM : ∀ y ∈ Icc h 0, ‖F ((v:ℂ)+(y:ℂ)*I)‖ ≤ M) :
    ‖verticalJoin F v h‖ ≤ M*(-h) := by
  rw [verticalJoin,norm_mul,norm_I,mul_one]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := h) (b := 0)
    (f := fun y : ℝ => F ((v:ℂ)+(y:ℂ)*I)) (C := M)
    (fun y hy => by
      rw [uIoc_of_le hh] at hy
      exact hM y ⟨hy.1.le,hy.2⟩)
  simpa only [zero_sub,abs_neg,abs_of_nonpos hh] using H

private theorem verticalJoin_eq_primitive {F G : ℂ → ℂ}
    (dG : ∀ z, HasDerivAt G (F z) z) (cF : Continuous F) (v h : ℝ) :
    verticalJoin F v h = G (v:ℂ)-G ((v:ℂ)+(h:ℂ)*I) := by
  let P (y : ℝ) : ℂ := (v:ℂ)+(y:ℂ)*I
  have cP : Continuous P :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have dP (y : ℝ) : HasDerivAt P I y := by
    have d : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa only [one_mul] using (d.mul_const I).const_add (v:ℂ)
  have C : Continuous (fun y => F (P y)*I) := (cF.comp cP).mul continuous_const
  have S : (∫ y in h..0, F (P y)*I) = G (P 0)-G (P h) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (dG (P y)).comp y (dP y))
      (C.intervalIntegrable h 0)
  rw [intervalIntegral.integral_mul_const] at S
  simpa only [verticalJoin,P,ofReal_zero,zero_mul,add_zero] using S

theorem integral_graph_eq_real {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {h slope : ℝ → ℝ} (dh : ∀ t, HasDerivAt h (slope t) t)
    (ir : Integrable (fun x : ℝ => F (x:ℂ)))
    (ig : Integrable (fun x : ℝ => F (graphPoint h x)*(1+(slope x:ℂ)*I)))
    (htop : Tendsto (fun v => verticalJoin F v (h v)) atTop (𝓝 0))
    (hbot : Tendsto (fun v => verticalJoin F v (h v)) atBot (𝓝 0)) :
    (∫ x : ℝ, F (x:ℂ)) = ∫ x : ℝ, F (graphPoint h x)*(1+(slope x:ℂ)*I) := by
  obtain ⟨G,dG⟩ := hF.isExactOn_univ
  have D (z : ℂ) := dG z (mem_univ z)
  let f (x : ℝ) := F (x:ℂ)
  let g (x : ℝ) := F (graphPoint h x)*(1+(slope x:ℂ)*I)
  let V (x : ℝ) := verticalJoin F x (h x)
  have rectilinear (a b : ℝ) : (∫ x in a..b, f x) = G (b:ℂ)-G (a:ℂ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (D (x:ℂ)).comp_ofReal)
      ir.intervalIntegrable
  have graph (a b : ℝ) : (∫ x in a..b, g x) = G (graphPoint h b)-G (graphPoint h a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ig.intervalIntegrable
    intro x _
    have d₁ : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have d₂ : HasDerivAt (graphPoint h) (1+(slope x:ℂ)*I) x :=
      d₁.add ((dh x).ofReal_comp.mul_const I)
    exact (D (graphPoint h x)).comp x d₂
  have side (v : ℝ) : V v = G (v:ℂ)-G (graphPoint h v) :=
    verticalJoin_eq_primitive D hF.continuous v (h v)
  have E (r : ℝ) : (∫ x in -r..r, f x)-(∫ x in -r..r, g x) = V r-V (-r) := by
    rw [rectilinear,graph,side r,side (-r)]
    ring
  have X₁ := intervalIntegral_tendsto_integral ir tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  have X₂ := intervalIntegral_tendsto_integral ig tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  have X := X₁.sub X₂
  change Tendsto (fun r : ℝ => (∫ x in -r..r, f x)-(∫ x in -r..r, g x)) atTop
    (𝓝 ((∫ x, f x)-(∫ x, g x))) at X
  have Y := htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  change Tendsto (fun r : ℝ => V r-V (-r)) atTop (𝓝 ((0:ℂ)-0)) at Y
  rw [sub_zero] at Y
  exact sub_eq_zero.mp (tendsto_nhds_unique (X.congr' (Eventually.of_forall E)) Y)

/-- Translating the negative real half-line leaves one vertical connector
over the origin. -/
theorem integral_Iic_shift {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ℝ)
    (ir : IntegrableOn (fun x : ℝ => F (x:ℂ)) (Iic 0))
    (ig : IntegrableOn (fun x : ℝ => F ((x:ℂ)+(h:ℂ)*I)) (Iic 0))
    (hbot : Tendsto (fun v => verticalJoin F v h) atBot (𝓝 0)) :
    (∫ x in Iic (0:ℝ), F (x:ℂ)) =
      (∫ x in Iic (0:ℝ), F ((x:ℂ)+(h:ℂ)*I))+verticalJoin F 0 h := by
  obtain ⟨G,dG⟩ := hF.isExactOn_univ
  have D (z : ℂ) := dG z (mem_univ z)
  let P (v : ℝ) : ℂ := (v:ℂ)+(h:ℂ)*I
  let f (x : ℝ) := F (x:ℂ)
  let g (x : ℝ) := F (P x)
  let V (x : ℝ) := verticalJoin F x h
  have E (v : ℝ) (hv : v ≤ 0) : (∫ x in v..0, f x)-(∫ x in v..0, g x) = V 0-V v := by
    have S : uIcc v 0 ⊆ Iic 0 := by rw [uIcc_of_le hv]; exact fun _ hx => hx.2
    have R : (∫ x in v..0, f x) = G (↑(0:ℝ))-G (v:ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (D (x:ℂ)).comp_ofReal)
        (ir.mono_set S).intervalIntegrable
    have T : (∫ x in v..0, g x) = G (P 0)-G (P v) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => G (P u))
        (f' := g) _ (ig.mono_set S).intervalIntegrable
      intro x _
      have d : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one,Function.comp_def,g] using (D (P x)).comp x (d.add_const ((h:ℂ)*I))
    have side (x : ℝ) : V x = G (x:ℂ)-G (P x) := verticalJoin_eq_primitive D hF.continuous x h
    rw [R,T,side 0,side v]
    ring
  have L := (intervalIntegral_tendsto_integral_Iic 0 ir (tendsto_id : Tendsto id (atBot : Filter ℝ) atBot)).sub
    (intervalIntegral_tendsto_integral_Iic 0 ig (tendsto_id : Tendsto id (atBot : Filter ℝ) atBot))
  have B := ((tendsto_const_nhds (x := V 0)).sub hbot)
  rw [sub_zero] at B
  have X := tendsto_nhds_unique
    (L.congr' ((eventually_le_atBot (0:ℝ)).mono (fun v hv => E v hv))) B
  change (∫ x in Iic (0:ℝ), f x)-(∫ x in Iic (0:ℝ), g x) = V 0 at X
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp X

end GLZ.Contours
