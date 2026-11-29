module

public import GLZ.JacobiSection
public import GLZ.SimpleBrackets
public import GLZ.Assembly

/-! Turning-point roots for each order when the positive spectral parameter is
sufficiently large. The rescaled section depends continuously on its reciprocal. -/

@[expose] public section

namespace GLZ

open Polynomial
open scoped Topology

private noncomputable def innerSection (N : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ h ∈ Finset.range (N/2+1),
    ((reduced h (N-2*h)).map (Int.castRingHom ℝ)).comp (1-C t*X) * X^h

private theorem eval_innerSection (N : ℕ) (t y : ℝ) : (innerSection N t).eval y =
    ∑ h ∈ Finset.range (N/2+1), ((reduced h (N-2*h)).map (Int.castRingHom ℝ)).eval (1-t*y)*y^h := by
  simp [innerSection,eval_finsetSum]

private theorem inner_zero (N : ℕ) (y : ℝ) : (innerSection N 0).eval y = (SectionMass.sectionOne N).eval y := by
  simp only [eval_innerSection,zero_mul,sub_zero,SectionMass.sectionOne,eval_finsetSum,eval_monomial]
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  simpa only [map_one,Int.coe_castRingHom] using (eval_map_apply (p := reduced h (N-2*h)) (Int.castRingHom ℝ) (1:ℤ))

private theorem inner_continuous (N : ℕ) (y : ℝ) : Continuous fun t : ℝ => (innerSection N t).eval y := by
  simp only [eval_innerSection]
  fun_prop

private theorem inner_pencil (N : ℕ) (y : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (innerSection N (1/c)).eval y = (pencil N c).eval (1-(1/c)*y) := by
  rw [eval_innerSection,pencil_eq_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [eval_mul,eval_pow,eval_C,eval_sub,eval_one,eval_X,sub_sub_cancel]
  rw [← mul_assoc,mul_one_div_cancel hc,one_mul]

/-- Every fixed positive order has all floor(N/2) distinct positive roots
strictly to the right of the turning point at sufficiently large c. -/
theorem pencil_roots_beyond_turn_eventually {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C < c →
      ∃ root : Fin (N/2) → ℝ, Function.Injective root ∧
        ∀ j, 1+1/(4*c) < root j ∧ (pencil N c).eval (root j) = 0 := by
  have hn : SectionMass.sectionOne N ≠ 0 := by
    intro h
    have eq := SectionMass.sectionOne_coefficient (h := 0) hN (Nat.zero_le _)
    rw [h,coeff_zero] at eq
    have pos : 0 < (((2*N-0).factorial : ℝ)/SectionMass.den 0 (N-2*0)) := by
      unfold SectionMass.den
      positivity
    linarith
  obtain ⟨r,hr,hz⟩ := SectionMass.sectionOne_negative_roots N
  obtain ⟨x,xneg,br⟩ := negative_brackets_of_roots hn (SectionMass.sectionOne_degree_le N)
    hr (fun j => (hz j).1) (fun j => (hz j).2)
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin (N/2),
      (innerSection N t).eval (x j.castSucc)*(innerSection N t).eval (x j.succ) < 0 := by
    apply Filter.eventually_all.mpr
    intro j
    have ct := (inner_continuous N (x j.castSucc)).mul (inner_continuous N (x j.succ))
    have ht : (innerSection N 0).eval (x j.castSucc)*(innerSection N 0).eval (x j.succ) < 0 := by
      simpa only [inner_zero] using (br j).2
    exact (ct.continuousAt (x := 0)).tendsto.eventually (eventually_lt_nhds ht)
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨1/ε,one_div_pos.mpr hε,?_⟩
  intro c hc
  have cp := (one_div_pos.mpr hε).trans hc
  have tpos := one_div_pos.mpr cp
  have ht : 1/c < ε := (one_div_lt (by positivity) hε).mpr hc
  have allSigns := ball (show 1/c ∈ Metric.ball (0:ℝ) ε by simpa [Real.dist_eq,abs_of_pos cp] using ht)
  obtain ⟨y,mono,root⟩ := roots_in_brackets x (fun j => ⟨(br j).1,allSigns j⟩)
  refine ⟨fun j => 1-(1/c)*y j,fun i j hij => mono.injective ?_,?_⟩
  · exact (mul_right_inj' tpos.ne').mp (sub_right_injective hij)
  · intro j
    have right : 1 < 1-(1/c)*y j := by
      have hy := (root j).1.2.trans (xneg j.succ)
      linarith [mul_neg_of_pos_of_neg tpos hy]
    have he : (pencil N c).eval (1-(1/c)*y j) = 0 := (inner_pencil N (y j) cp.ne').symm.trans (root j).2
    refine ⟨lt_of_not_ge (fun h => ?_),he⟩
    exact (pencil_pos_through_turn hN cp (by linarith) h).ne' he

end GLZ
