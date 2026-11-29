module

public import GLZ.SaddleGraphRange
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.Monotone

/-! The inverse radial parameter is an order isomorphism on each
half-contour. The two complex lifts have the exact inverse Jacobian. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter
open scoped Topology

private def signedSaddleReal (right : Bool) (x : ℝ) : ℝ := if right then x else -x

private theorem signedSaddleReal_ne (right : Bool) {x : ℝ} (hx : 0 < x) :
    signedSaddleReal right x ≠ 0 := by
  cases right <;> simpa only [signedSaddleReal,Bool.false_eq_true,if_false,if_true,neg_ne_zero] using hx.ne'

private noncomputable def rayTimeMap {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (x : Ioi (0:ℝ)) : Ioi (0:ℝ) :=
  ⟨saddleGraphTime W β (signedSaddleReal right x),
    saddleGraphTime_pos hW hβ (signedSaddleReal_ne right x.2)⟩

private theorem rayTimeMap_strictMono {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) : StrictMono (rayTimeMap hW hβ right) := by
  intro x y h
  have e : (x:ℝ) < y := h
  obtain ⟨anti,mono⟩ := saddleGraphTime_strictMono hW hβ
  change saddleGraphTime W β (signedSaddleReal right x) < saddleGraphTime W β (signedSaddleReal right y)
  cases right
  · simpa only [signedSaddleReal,Bool.false_eq_true,if_false] using
      anti (neg_lt_zero.mpr y.2) (neg_lt_zero.mpr x.2) (neg_lt_neg e)
  · simpa only [signedSaddleReal,if_true] using mono x.2 y.2 e

private theorem rayTimeMap_surjective {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) : Function.Surjective (rayTimeMap hW hβ right) := by
  intro t
  obtain ⟨l,r⟩ := saddleGraphTime_inverse hW hβ t.2
  cases right
  · obtain ⟨x,⟨hx,eq⟩⟩ := l.exists
    refine ⟨⟨-x,neg_pos.mpr hx⟩,Subtype.ext ?_⟩
    simpa only [rayTimeMap,signedSaddleReal,Bool.false_eq_true,if_false,neg_neg] using eq
  · obtain ⟨x,⟨hx,eq⟩⟩ := r.exists
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    simpa only [rayTimeMap,signedSaddleReal,if_true] using eq

private noncomputable def saddleRayOrder {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) : Ioi (0:ℝ) ≃o Ioi (0:ℝ) :=
  StrictMono.orderIsoOfSurjective (rayTimeMap hW hβ right)
    (rayTimeMap_strictMono hW hβ right) (rayTimeMap_surjective hW hβ right)

@[no_expose] noncomputable def saddleRayReal {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (t : ℝ) : ℝ :=
  if h : 0 < t then signedSaddleReal right ((saddleRayOrder hW hβ right).symm ⟨t,h⟩).val else 0

theorem saddleRayReal_of_nonpos {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : t ≤ 0) :
    saddleRayReal hW hβ right t = 0 := by
  rw [saddleRayReal,dite_eq_right (not_lt_of_ge ht)]

theorem saddleRayReal_spec {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) :
    let v := saddleRayReal hW hβ right t
    (if right then 0 < v else v < 0) ∧ saddleGraphTime W β v = t := by
  let e := saddleRayOrder hW hβ right
  let x := e.symm (⟨t,ht⟩ : Ioi (0:ℝ))
  have eq : rayTimeMap hW hβ right x = ⟨t,ht⟩ := e.apply_symm_apply _
  unfold saddleRayReal
  rw [dif_pos ht]
  refine ⟨?_,congrArg Subtype.val eq⟩
  change (if right then 0 < signedSaddleReal right x else signedSaddleReal right x < 0)
  cases right <;> simp [signedSaddleReal,show 0 < (x:ℝ) from x.2]

theorem saddleRayReal_tendsto_right {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : Tendsto (saddleRayReal hW hβ true) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  let x := max 1 a
  have xp : 0 < x := zero_lt_one.trans_le (le_max_left _ _)
  have tp := saddleGraphTime_pos hW hβ xp.ne'
  filter_upwards [eventually_ge_atTop (saddleGraphTime W β x)] with t ht
  obtain ⟨hp,eq⟩ := saddleRayReal_spec hW hβ true (tp.trans_le ht)
  refine (show a ≤ x from le_max_right 1 a).trans ?_
  by_contra! h
  have p := (saddleGraphTime_strictMono hW hβ).2 hp xp h
  rw [eq] at p
  exact (not_lt_of_ge ht) p

theorem saddleRayReal_tendsto_left {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : Tendsto (saddleRayReal hW hβ false) atTop atBot := by
  apply tendsto_atBot.2
  intro a
  let x := min (-1) a
  have xp : x < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have tp := saddleGraphTime_pos hW hβ xp.ne
  filter_upwards [eventually_ge_atTop (saddleGraphTime W β x)] with t ht
  obtain ⟨hp,eq⟩ := saddleRayReal_spec hW hβ false (tp.trans_le ht)
  refine le_trans ?_ (show x ≤ a from min_le_right (-1) a)
  by_contra! h
  have p := (saddleGraphTime_strictMono hW hβ).1 xp hp h
  rw [eq] at p
  exact (not_lt_of_ge ht) p

private theorem saddleRayReal_continuousAt {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) :
    ContinuousAt (saddleRayReal hW hβ right) t := by
  let e := saddleRayOrder hW hβ right
  have C : Continuous (fun x : Ioi (0:ℝ) => (e.symm x : ℝ)) := continuous_subtype_val.comp e.symm.continuous
  have CS : Continuous (fun x : Ioi (0:ℝ) => signedSaddleReal right (e.symm x)) := by
    cases right
    · change Continuous (fun x : Ioi (0:ℝ) => -(e.symm x : ℝ))
      exact C.neg
    · simpa only [signedSaddleReal,if_true] using C
  have A : ContinuousOn (saddleRayReal hW hβ right) (Ioi 0) := by
    apply continuousOn_iff_continuous_restrict.mpr
    convert CS using 1
    funext x
    simp only [Set.restrict_apply,saddleRayReal,dif_pos (show 0 < (x:ℝ) from x.2),e]
  exact (A t ht).continuousAt (isOpen_Ioi.mem_nhds ht)

noncomputable def saddleRayPoint {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (t : ℝ) : ℂ :=
  saddleGraphPoint W β (saddleRayReal hW hβ right t)

private theorem saddleRayReal_ne {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) :
    saddleRayReal hW hβ right t ≠ 0 := by
  have h := (saddleRayReal_spec hW hβ right ht).1
  cases right
  · exact (show saddleRayReal hW hβ false t < 0 from h).ne
  · exact (show 0 < saddleRayReal hW hβ true t from h).ne'

theorem saddleRayPoint_exact {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) :
    saddleParameter W (Real.cos β) (saddleRayPoint hW hβ right t) =
      saddleValue W β*((1+t:ℝ):ℂ) := by
  rw [saddleRayPoint,saddleGraphPoint_ray hW hβ (saddleRayReal_ne hW hβ right ht),
    (saddleRayReal_spec hW hβ right ht).2]

theorem saddleRayPoint_unique {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) {v δ : ℝ}
    (hv : if right then 0 < v else v < 0) (hδ : δ ∈ Ioo 0 Real.pi)
    (ray : saddleParameter W (Real.cos β) ((v:ℂ)+(δ:ℂ)*I) =
      saddleValue W β*((1+t:ℝ):ℂ)) :
    saddleRayPoint hW hβ right t = (v:ℂ)+(δ:ℂ)*I := by
  have vn : v ≠ 0 := by
    cases right
    · exact (show v < 0 from hv).ne
    · exact (show 0 < v from hv).ne'
  have sh : Real.sinh v ≠ 0 := fun h => vn (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  have rp := realPart_pos hβ
  have sinθ := congrArg Complex.im ray
  have cosθ := congrArg Complex.re ray
  rw [mul_im,saddleValue_im,ofReal_re,ofReal_im,mul_zero,zero_add] at sinθ
  rw [mul_re,saddleValue_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at cosθ
  have S := saddleSeam_spec hβ vn
  have B : Real.sinh v*Real.cos (saddleSeam β v) = Real.cos β*v := by
    rw [S.2.2,mul_div_cancel₀ _ sh]
  have C : 0 < Real.sinh v*(Real.cos (saddleSeam β v)-Real.cos δ) := by
    rw [(saddleParameter_parts W (Real.cos β) v δ).2,← B,← mul_sub] at sinθ
    linarith only [sinθ,mul_pos hW ht]
  have D : saddleSeam β v ∈ Icc 0 Real.pi :=
    ⟨(hβ.1.trans S.1).le,by linarith only [S.2.1,Real.pi_pos]⟩
  have inside : if v < 0 then δ ∈ Ioo 0 (saddleSeam β v) else δ ∈ Ioo (saddleSeam β v) Real.pi := by
    rcases lt_or_gt_of_ne vn with s | s
    · rw [if_pos s]
      refine ⟨hδ.1,?_⟩
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (Real.sinh_neg_iff.mpr s).le
        (sub_nonneg.mpr (Real.strictAntiOn_cos.antitoneOn D (Ioo_subset_Icc_self hδ) h)))) C
    · rw [if_neg (not_lt_of_ge s.le)]
      refine ⟨?_,hδ.2⟩
      by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sinh_pos_iff.mpr s).le
        (sub_nonpos.mpr (Real.strictAntiOn_cos.antitoneOn (Ioo_subset_Icc_self hδ) D h)))) C
  have eq : saddleGraphGap W β v δ = 0 := by
    rw [saddleGraphGap_eq,sinθ,cosθ]
    ring
  have H := saddleGraphAngle_eq_of_conditions hW hβ vn inside eq
  have T : saddleGraphTime W β v = t := by
    rw [saddleGraphTime,saddleGraphPoint,H,cosθ]
    field_simp [rp.ne'] <;> ring
  have r : saddleRayReal hW hβ right t = v := by
    obtain ⟨a,b⟩ := saddleGraphTime_inverse hW hβ ht
    obtain ⟨p,q⟩ := saddleRayReal_spec hW hβ right ht
    cases right
    · exact a.unique ⟨p,q⟩ ⟨hv,T⟩
    · exact b.unique ⟨p,q⟩ ⟨hv,T⟩
  rw [saddleRayPoint,r,saddleGraphPoint,H]

private theorem saddleGraph_slope_ne {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    2*I*((Real.cos β:ℂ)-Complex.cosh (saddleGraphPoint W β v)) ≠ 0 := by
  intro e
  have E := (saddleParameterSlope_parts β v (saddleGraphAngle W β v)).1
  change (2*I*((Real.cos β:ℂ)-Complex.cosh (saddleGraphPoint W β v))).re = _ at E
  rw [e,zero_re] at E
  have sn : Real.sinh v ≠ 0 := fun e => hv (Real.sinh_injective (e.trans Real.sinh_zero.symm))
  have h := saddleGraphAngle_mem (v := v) hW hβ
  exact (mul_ne_zero (mul_ne_zero (by norm_num) sn) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne') E.symm

theorem saddleRayPoint_deriv {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t) :
    let z := saddleRayPoint hW hβ right t
    let D := 2*I*((Real.cos β:ℂ)-Complex.cosh z)
    HasDerivAt (saddleRayPoint hW hβ right) (saddleValue W β/D) t := by
  let v := saddleRayReal hW hβ right
  let Z := saddleRayPoint hW hβ right
  let C := saddleValue W β
  let D := 2*I*((Real.cos β:ℂ)-Complex.cosh (Z t))
  let d := saddleGraphAngular W β (v t) (saddleGraphAngle W β (v t))
  have nv : v t ≠ 0 := saddleRayReal_ne hW hβ right ht
  have dn : D ≠ 0 := saddleGraph_slope_ne hW hβ nv
  have an : d ≠ 0 := right_ne_zero_of_mul (ne_of_gt (saddleGraphAngle_spec hW hβ nv).2.2)
  have T := saddleGraphTime_deriv hW hβ nv
  change HasDerivAt (saddleGraphTime W β) (normSq D/d) (v t) at T
  have eq : ∀ᶠ u in 𝓝 t, saddleGraphTime W β (v u) = u := by
    filter_upwards [eventually_gt_nhds ht] with u hu using (saddleRayReal_spec hW hβ right hu).2
  have V := HasDerivAt.of_local_left_inverse (saddleRayReal_continuousAt hW hβ right ht)
    T (div_ne_zero (normSq_pos.mpr dn).ne' an) eq
  have Q := (saddleGraphAngle_differentiableAt hW hβ nv).comp t V.differentiableAt
  have J : DifferentiableAt ℝ Z t := by
    unfold Z saddleRayPoint saddleGraphPoint
    exact V.ofReal_comp.differentiableAt.add (Q.hasDerivAt.ofReal_comp.differentiableAt.mul_const I)
  have Y := (saddleParameter_deriv W (Real.cos β) (Z t)).comp t J.hasDerivAt
  change HasDerivAt (fun u => saddleParameter W (Real.cos β) (Z u)) (D*deriv Z t) t at Y
  have E : (fun u => saddleParameter W (Real.cos β) (Z u)) =ᶠ[𝓝 t]
      fun u => C*((1+u:ℝ):ℂ) := by
    filter_upwards [eventually_gt_nhds ht] with u hu using saddleRayPoint_exact hW hβ right hu
  have F : HasDerivAt (fun u : ℝ => C*((1+u:ℝ):ℂ)) C t := by
    have M := (((hasDerivAt_id t).const_add 1).ofReal_comp).const_mul C
    simpa only [id_eq,ofReal_one,mul_one] using M
  have A : D*deriv Z t = C := Y.deriv.symm.trans (F.congr_of_eventuallyEq E).deriv
  have B : deriv Z t = C/D := (eq_div_iff dn).mpr (by rwa [mul_comm])
  change HasDerivAt Z (C/D) t
  rw [← B]
  exact J.hasDerivAt

theorem saddleRayPoint_deriv_continuousOn {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) :
    ContinuousOn (deriv (saddleRayPoint hW hβ right)) (Ioi 0) := by
  let Z := saddleRayPoint hW hβ right
  let D (t : ℝ) := 2*I*((Real.cos β:ℂ)-Complex.cosh (Z t))
  have cZ : ContinuousOn Z (Ioi 0) :=
    fun t ht => (saddleRayPoint_deriv hW hβ right ht).continuousAt.continuousWithinAt
  have cD : ContinuousOn D (Ioi 0) :=
    (continuousOn_const.sub (Complex.continuous_cosh.comp_continuousOn cZ)).const_mul _
  have c : ContinuousOn (fun t => saddleValue W β/D t) (Ioi 0) :=
    continuousOn_const.div cD (fun t ht => saddleGraph_slope_ne hW hβ (saddleRayReal_ne hW hβ right ht))
  exact c.congr (fun t ht => (saddleRayPoint_deriv hW hβ right ht).deriv)

end GLZ.PositivePhase
