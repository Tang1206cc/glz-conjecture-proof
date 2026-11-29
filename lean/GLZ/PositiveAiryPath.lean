module

public import GLZ.AiryContourDecay
public import GLZ.GraphContour

/-! The vertical segment above the origin and an initial horizontal
segment can be replaced by the saddle-facing slant. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex MeasureTheory

theorem upperContour_eq_slant {F : ℂ → ℂ} (hF : Differentiable ℂ F) (β : ℝ) :
    let L := Real.pi/2-β
    (∫ δ in (0:ℝ)..(Real.pi/2), F (shiftedPoint 0 δ))*I+
        (∫ v in (0:ℝ)..L, F (v:ℂ)) =
      (∫ δ in (0:ℝ)..β, F (shiftedPoint 0 δ))*I+
        (∫ v in (0:ℝ)..L, F (shiftedPoint v (β+v)))*(1+I) := by
  dsimp only
  obtain ⟨G,dG⟩ := hF.isExactOn_univ
  have D (z : ℂ) := dG z (Set.mem_univ z)
  let U := shiftedPoint 0
  let L := Real.pi/2-β
  let S (v : ℝ) := shiftedPoint v (β+v)
  have df (v : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
  have du (v : ℝ) : HasDerivAt U I v := by
    unfold U shiftedPoint
    simpa only [one_mul] using
      (((df v).mul_const I).const_add ((0:ℝ):ℂ)).sub_const (((Real.pi/2:ℝ):ℂ)*I)
  have ds (v : ℝ) : HasDerivAt S (1+I) v := by
    let h := (β:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I
    have eq : S = fun x : ℝ => (x:ℂ)*(1+I)+h := by
      funext x
      unfold S shiftedPoint h
      rw [ofReal_add]
      ring
    rw [eq]
    simpa only [one_mul] using ((df v).mul_const (1+I)).add_const h
  have integrate {P : ℝ → ℂ} {w : ℂ} (dP : ∀ v, HasDerivAt P w v) (u v : ℝ) :
      (∫ x in u..v, F (P x))*w = G (P v)-G (P u) := by
    have cP : Continuous P := continuous_iff_continuousAt.mpr fun x => (dP x).continuousAt
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (D (P x)).comp x (dP x))
      (((hF.continuous.comp cP).mul continuous_const : Continuous (fun x => F (P x)*w)).intervalIntegrable u v)
  change (∫ δ in (0:ℝ)..(Real.pi/2), F (U δ))*I+(∫ v in (0:ℝ)..L, F (v:ℂ)) =
    (∫ δ in (0:ℝ)..β, F (U δ))*I+(∫ v in (0:ℝ)..L, F (S v))*(1+I)
  rw [integrate du,show (∫ v in (0:ℝ)..L, F (v:ℂ)) = G (L:ℂ)-G ((0:ℝ):ℂ) by
    simpa only [mul_one] using integrate df 0 L,integrate du,integrate ds]
  have e₁ : U (Real.pi/2) = ((0:ℝ):ℂ) := shiftedPoint_real 0
  have e₂ : S 0 = U β := by unfold S U; rw [add_zero]
  have e₃ : S L = (L:ℂ) := by
    unfold S
    rw [show β+L = Real.pi/2 by unfold L; ring,shiftedPoint_real]
  rw [e₁,e₂,e₃]
  ring

end GLZ.PositivePhase
