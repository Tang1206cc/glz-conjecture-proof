module

public import GLZ.Mobius
public import GLZ.Stieltjes
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! The nonpositive half of the real spectral parameter axis. -/

@[expose] public section

namespace GLZ

open Polynomial Set
open scoped ComplexConjugate

/-- Positive leading coefficient and all complex zeros on the nonnegative real axis. -/
private structure PosZeros (p : ℝ[X]) : Prop where
  lead : 0 < p.leadingCoeff
  roots : ∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ 0 ≤ z.re

private theorem PosZeros.splits {p : ℝ[X]} (H : PosZeros p) : p.Splits := by
  apply Splits.of_splits_map_of_injective (i := Complex.ofRealHom)
    Complex.ofReal_injective (IsAlgClosed.splits _)
  intro z hz
  have e := (isRoot_of_mem_roots hz : (p.map Complex.ofRealHom).eval z = 0)
  rw [IsRoot, eval_map] at e
  exact ⟨z.re, Complex.ext rfl (by simpa using (H.roots z e).1.symm)⟩

private theorem PosZeros.upper {p : ℝ[X]} (H : PosZeros p) {z : ℂ} (hz : 0 < z.im) :
    aeval z p ≠ 0 := fun he => hz.ne' (H.roots z he).1

private theorem deriv_convex {p : ℂ[X]} {K : Set ℂ} (hc : Convex ℝ K)
    (hd : 0 < p.natDegree) (roots : ∀ z, p.eval z = 0 → z ∈ K) :
    ∀ z, p.derivative.eval z = 0 → z ∈ K := by
  intro z hz
  have hne := derivative_ne_zero.mpr hd.ne'
  have hmem : z ∈ p.derivative.rootSet ℂ := by rw [mem_rootSet_of_ne hne]; simpa using hz
  apply convexHull_min (t := K) _ hc (rootSet_derivative_subset_convexHull_rootSet
    (natDegree_pos_iff_degree_pos.mp hd) hmem)
  intro w hw
  exact roots w (by simpa using (mem_rootSet_of_ne (ne_zero_of_natDegree_gt hd)).mp hw)

private theorem PosZeros.deriv {p : ℝ[X]} (H : PosZeros p) (hd : 0 < p.natDegree) :
    PosZeros p.derivative := by
  refine ⟨by rw [leadingCoeff_derivative]; exact mul_pos H.lead (by exact_mod_cast hd), ?_⟩
  let K := {z : ℂ | z.im = 0} ∩ {z : ℂ | 0 ≤ z.re}
  have hc : Convex ℝ K := (convex_hyperplane Complex.imLm.isLinear 0).inter
    (convex_halfSpace_ge Complex.reLm.isLinear 0)
  have deg : 0 < (p.map Complex.ofRealHom).natDegree := by
    rwa [natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective]
  have root (z : ℂ) (hz : (p.map Complex.ofRealHom).eval z = 0) : z ∈ K := by
    rw [eval_map] at hz
    exact H.roots z hz
  intro z hz
  apply deriv_convex hc deg root
  rw [derivative_map, eval_map]
  exact hz

private theorem PosZeros.neg_value {p : ℝ[X]} (H : PosZeros p) {x : ℝ} (hx : x < 0) :
    ∃ t : ℝ, 0 < t ∧ p.eval x = (-1)^p.natDegree * t := by
  have hr (r : ℝ) (h : r ∈ p.roots) : 0 ≤ r := by
    have he := (isRoot_of_mem_roots h : p.eval r = 0)
    have ez : aeval (r:ℂ) p = 0 := by
      rw [show aeval (r:ℂ) p = ((p.eval r : ℝ):ℂ) from aeval_ofReal p r, he]
      rfl
    exact (H.roots r ez).2
  let vals := p.roots.map (fun r => r-x)
  have hv : 0 < vals.prod := by
    apply Multiset.prod_pos
    intro t ht
    obtain ⟨r, hm, rfl⟩ := Multiset.mem_map.mp ht
    exact sub_pos.mpr (hx.trans_le (hr r hm))
  refine ⟨p.leadingCoeff * vals.prod, mul_pos H.lead hv, ?_⟩
  have hm : p.roots.map (fun r => x-r) = vals.map Neg.neg := by simp [vals]
  rw [H.splits.eval_eq_prod_roots, hm, Multiset.prod_map_neg, show vals.card = p.natDegree from
    (Multiset.card_map ..).trans H.splits.natDegree_eq_card_roots.symm]
  ring

private theorem neg_product {p q : ℝ[X]} (hp : PosZeros p) (hq : PosZeros q)
    (hd : p.natDegree = q.natDegree) {x : ℝ} (hx : x < 0) : 0 < p.eval x * q.eval x := by
  obtain ⟨a,ha,ea⟩ := hp.neg_value hx
  obtain ⟨b,hb,eb⟩ := hq.neg_value hx
  rw [ea, eb, hd, mul_mul_mul_comm]
  exact mul_pos (mul_self_pos.mpr (pow_ne_zero _ (by norm_num))) (mul_pos ha hb)

private theorem proper_deriv {p q : ℝ[X]} (H : ProperPair p q)
    (hd : 0 < q.natDegree) (hq : 0 < q.leadingCoeff) : ProperPair p.derivative q.derivative := by
  intro z u hz hu he
  let P := p.map Complex.ofRealHom - C u * q.map Complex.ofRealHom
  have hP : 0 < P.natDegree := by
    apply hd.trans_le (le_natDegree_of_ne_zero (n := q.natDegree) (p := P) ?_)
    intro ez
    simp only [P, coeff_sub, coeff_C_mul, coeff_map, sub_eq_zero] at ez
    have ei := congrArg Complex.im ez
    change (0:ℝ) = (u * ((q.coeff q.natDegree : ℝ):ℂ)).im at ei
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at ei
    change 0 = u.im * q.leadingCoeff at ei
    exact (mul_pos hu hq).ne' ei.symm
  have noUp (t : ℂ) (ht : P.eval t = 0) : t ∈ {x : ℂ | x.im ≤ 0} := by
    change t.im ≤ 0
    by_contra! hh
    apply H t u hh hu
    simpa [P, eval_map, aeval_def, sub_eq_zero, show Complex.ofRealHom = algebraMap ℝ ℂ from rfl] using ht
  have hD : P.derivative.eval z = 0 := by
    simp only [P, derivative_sub, derivative_C_mul, derivative_map, eval_sub, eval_mul, eval_C,
      eval_map, sub_eq_zero]
    exact he
  exact (not_lt_of_ge (deriv_convex (convex_halfSpace_le Complex.imLm.isLinear 0) hP noUp z hD)) hz

private theorem posZeros_of_exclusions {p : ℝ[X]} (hl : 0 < p.leadingCoeff)
    (upper : ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0)
    (neg : ∀ x : ℝ, x < 0 → p.eval x ≠ 0) : PosZeros p := by
  refine ⟨hl, fun z hz => ?_⟩
  have hi : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with hn | he | hp
    · exact (upper (conj z) (by simpa using hn) (by rw [aeval_conj, hz, map_zero])).elim
    · exact he
    · exact (upper z hp hz).elim
  refine ⟨hi, ?_⟩
  by_contra! h
  have hv : (z.re:ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
  have e : (((p.eval z.re : ℝ):ℂ)) = 0 := by
    rw [← show aeval (z.re:ℂ) p = ((p.eval z.re : ℝ):ℂ) from aeval_ofReal p z.re, hv, hz]
  exact neg z.re h (Complex.ofReal_eq_zero.mp e)

private theorem PosZeros.mul {p q : ℝ[X]} (hp : PosZeros p) (hq : PosZeros q) : PosZeros (p*q) := by
  refine ⟨by rw [leadingCoeff_mul]; exact mul_pos hp.lead hq.lead, fun z h => ?_⟩
  rw [map_mul, mul_eq_zero] at h
  exact h.elim (hp.roots z) (hq.roots z)

private theorem xPos : PosZeros X := ⟨by simp, by
  intro z hz
  simp only [aeval_X] at hz
  simp [hz]⟩

private theorem vPos : PosZeros (X*(X-1)) := by
  apply xPos.mul
  refine ⟨by rw [show (X-1 : ℝ[X]).leadingCoeff = 1 by simpa using (monic_X_sub_C (1:ℝ)).leadingCoeff]; norm_num, ?_⟩
  intro z h
  simp only [map_sub, aeval_X, map_one, sub_eq_zero] at h
  simp [h]

private structure Positioned (p q : ℝ[X]) : Prop where
  first : PosZeros p
  second : PosZeros q
  degree : p.natDegree = q.natDegree
  nonconstant : 0 < q.natDegree
  proper : ProperPair p q

private theorem div_real_im (z : ℂ) (b : ℝ) : (z/(b:ℂ)).im = z.im / b := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, div_eq_mul_inv]

private theorem Positioned.step {p q : ℝ[X]} (H : Positioned p q) {b : ℝ} (hb : 0 < b) :
    Positioned (X * mobiusEuler q) (X * mobiusEuler q + C (-b) * mobiusEuler p) := by
  let A := p.derivative
  let B := q.derivative
  let V : ℝ[X] := X*(X-1)
  let f := X*B
  let g := f - C b*A
  have ha : PosZeros A := H.first.deriv (H.degree ▸ H.nonconstant)
  have hB : PosZeros B := H.second.deriv H.nonconstant
  have hd : A.natDegree = B.natDegree := by simp [A,B,natDegree_derivative,H.degree]
  have bn : B ≠ 0 := leadingCoeff_ne_zero.mp hB.lead.ne'
  have hfd : f.natDegree = B.natDegree+1 := natDegree_X_mul bn
  have small : (C b * A).natDegree < f.natDegree := by rw [natDegree_C_mul hb.ne', hd, hfd]; omega
  have hgd : g.natDegree = f.natDegree := natDegree_sub_eq_left_of_natDegree_lt small
  have hfl := xPos.mul hB
  have hgl : 0 < g.leadingCoeff := by
    rw [show g = f - C b * A from rfl, leadingCoeff_sub_of_degree_lt (degree_lt_degree small)]
    exact hfl.lead
  have ord : ProperPair A B := proper_deriv H.proper H.nonconstant H.second.lead
  have psign (x : ℝ) (hx : x < 0) : 0 < A.eval x * B.eval x := neg_product ha hB hd hx
  have hg : PosZeros g := posZeros_of_exclusions hgl (by
    intro z hz e
    have hzb : 0 < (z/(b:ℂ)).im := by rw [div_real_im]; exact div_pos hz hb
    apply ord z (z/(b:ℂ)) hz hzb
    have be : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [g,f,map_sub,map_mul,aeval_X,aeval_C,sub_eq_zero] at e
    change z * aeval z B = (b:ℂ) * aeval z A at e
    field_simp
    linear_combination -e) (by
    intro x hx eg
    have h := psign x hx
    simp only [g, f, eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero] at eg
    have eq := congrArg (fun y : ℝ => y * B.eval x) eg
    nlinarith [mul_pos hb h, mul_nonpos_of_nonpos_of_nonneg hx.le (sq_nonneg (B.eval x))])
  have proper : ProperPair f g := by
    intro z u hz hu he
    let w : ℂ := (1-u⁻¹)/(b:ℂ)
    have une : u ≠ 0 := fun h => hu.ne' (by simp [h])
    have be : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hw : 0 < w.im := by
      dsimp only [w]
      rw [div_real_im, Complex.sub_im, Complex.one_im, zero_sub, Complex.inv_im]
      exact div_pos (neg_pos.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) (Complex.normSq_pos.mpr une))) hb
    apply ord.mul_variable hd.le bn psign z w hz hw
    simp only [g, f, map_sub, map_mul, aeval_X, aeval_C] at he
    change z * aeval z B = u * (z * aeval z B - (b:ℂ) * aeval z A) at he
    unfold w
    field_simp
    linear_combination he
  have hV : PosZeros V := vPos
  have vn : V ≠ 0 := leadingCoeff_ne_zero.mp hV.lead.ne'
  have fnz : f ≠ 0 := leadingCoeff_ne_zero.mp hfl.lead.ne'
  have gnz : g ≠ 0 := leadingCoeff_ne_zero.mp hg.lead.ne'
  have first : X*mobiusEuler q = V*f := by dsimp [V,f,B,mobiusEuler]; ring
  have second : X*mobiusEuler q + C (-b)*mobiusEuler p = V*g := by
    dsimp [V,g,f,A,B,mobiusEuler]; rw [map_neg]; ring
  rw [first, show V*f+C (-b)*mobiusEuler p = V*g from first ▸ second]
  refine ⟨hV.mul hfl, hV.mul hg, ?_, ?_, ?_⟩
  · rw [natDegree_mul vn fnz, natDegree_mul vn gnz, hgd]
  · rw [natDegree_mul vn gnz, hgd, hfd]; omega
  · intro z u hz hu he
    apply proper z u hz hu
    rw [map_mul (aeval z) V f, map_mul (aeval z) V g, mul_left_comm u] at he
    exact mul_left_cancel₀ (hV.upper hz) he

private theorem initial_position : Positioned X X where
  first := xPos
  second := xPos
  degree := rfl
  nonconstant := by simp
  proper := by
    intro z u hz hu e
    simp only [aeval_X] at e
    have zn : z ≠ 0 := fun h => hz.ne' (by simp [h])
    have h : u = 1 := mul_right_cancel₀ zn (by simpa using e.symm : u*z = 1*z)
    simp [h] at hu

/-- All negative real parameters in every positive order. -/
theorem pencil_negative_splits (n : ℕ) (hn : 0 < n) {c : ℝ} (hc : c < 0) : (pencil n c).Splits := by
  have H (j : ℕ) : Positioned (mobiusPair c j).1 (mobiusPair c j).2 := by
    induction j with
    | zero => exact initial_position
    | succ j ih =>
      simpa only [mobiusPair, neg_neg] using ih.step (neg_pos.mpr hc)
  exact pencil_splits_of_mobiusPair hn c (H n).first.splits

end GLZ
