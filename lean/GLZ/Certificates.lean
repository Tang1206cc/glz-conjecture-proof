module

public import GLZ.Roots
public import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Order.Fin.Basic
import Mathlib.Data.List.OfFn

/-! A certificate consists of increasing rational points whose polynomial values
alternate strictly in sign. All numerical tests use integer arithmetic. -/

@[expose] public section

namespace GLZ

open Polynomial

/-- Coefficients are in ascending degree order. -/
def stepList (d : ℕ) (a : List ℤ) : List ℤ :=
  List.ofFn (n := a.length + 1) fun j =>
    match (j : ℕ) with
    | 0 => 0
    | t+1 => (t+1 : ℤ) * a.getD (t+1) 0 + ((d:ℤ)-t) * a.getD t 0

private theorem stepList_spec (d : ℕ) (a : List ℤ) :
    ofCoeffList (stepList d a) = eulerStep d (ofCoeffList a) := by
  ext j
  rw [coeff_ofCoeffList]
  cases j with
  | zero => simp [stepList, List.getD_eq_getElem?_getD]
  | succ j =>
    rw [eulerStep_coeff_succ, coeff_ofCoeffList, coeff_ofCoeffList]
    by_cases h : j < a.length
    · simp [stepList, List.getD_eq_getElem?_getD, h]
    · have h₂ : a.length ≤ j+1 := by omega
      simp [stepList, List.getD_eq_getElem?_getD, h,
        List.getElem?_eq_none h₂]

/-- Increasing the number of deletions is structural recursion in the current
row. Its retained contribution uses the preceding row. -/
def coeffRow : ℕ → ℕ → List ℤ
  | 0 => Nat.rec [1] (fun i prev => stepList (2*i+1) prev)
  | h+1 => Nat.rec (stepList (3*h+2) (stepList (3*h+1) (coeffRow h 0)))
      (fun i prev =>
        let kept := stepList (3*h+2*(i+1)+2) (stepList (3*h+2*(i+1)+1) (coeffRow h (i+1)))
        let deleted := stepList (3*(h+1)+2*i+1) prev
        kept.zipWithAll (fun a b => a.getD 0 + b.getD 0) deleted)

theorem coeffRow_spec (h i : ℕ) : ofCoeffList (coeffRow h i) = numerator h i := by
  induction h, i using numerator.induct with
  | case1 => simp [coeffRow, numerator, ofCoeffList_cons, ofCoeffList_nil]
  | case2 h ih =>
    change ofCoeffList (stepList _ (stepList _ (coeffRow h 0))) = _
    simp [stepList_spec, ih, numerator, retain]
  | case3 i ih =>
    change ofCoeffList (stepList _ (coeffRow 0 i)) = _
    simp [stepList_spec, ih, numerator, deleteBar]
  | case4 h i ih₁ ih₂ =>
    change ofCoeffList ((stepList _ (stepList _ (coeffRow h (i+1)))).zipWithAll
      (fun a b => a.getD 0 + b.getD 0) (stepList _ (coeffRow (h+1) i))) = _
    rw [ofCoeffList_zipWithAll_add]
    simp [stepList_spec, ih₁, ih₂, numerator, retain, deleteBar]

/-- The pair (a,b) denotes a/(b+1), so every probe has positive denominator. -/
abbrev Probe := ℤ × ℕ

def Probe.den (q : Probe) : ℤ := (q.2 : ℤ) + 1

noncomputable def Probe.real (q : Probe) : ℝ := q.1 / (q.den : ℝ)

/-- Homogeneous Horner evaluation, returning the scaled value and its scale. -/
def horner (q : Probe) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: cs =>
    let (v, b) := horner q cs
    (c * (q.den * b) + q.1 * v, q.den * b)

private theorem horner_spec (q : Probe) (cs : List ℤ) :
    0 < (horner q cs).2 ∧
    ((horner q cs).1 : ℝ) = (horner q cs).2 * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) q.real := by
  induction cs with
  | nil => simp [horner, ofCoeffList_nil]
  | cons c cs ih =>
    have hb : (0:ℤ) < q.den := by unfold Probe.den; omega
    have hbr : (q.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    constructor
    · exact mul_pos hb ih.1
    · have hq : (q.den : ℝ) * q.real = (q.1 : ℝ) := by
        unfold Probe.real
        field_simp
      simp only [horner, ofCoeffList_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X,
        Int.cast_add, Int.cast_mul]
      change (c : ℝ) * ((q.den : ℝ) * ((horner q cs).2 : ℝ)) +
        (q.1 : ℝ) * ((horner q cs).1 : ℝ) = ((q.den : ℝ) * ((horner q cs).2 : ℝ)) *
        ((c : ℝ) + q.real * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) q.real)
      rw [ih.2]
      linear_combination -((horner q cs).2 : ℝ) *
        (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) q.real * hq

/-- Adjacent real intervals are strictly ordered and have opposite endpoint signs. -/
def alternates (cs : List ℤ) (a b : Probe) : Bool :=
  decide (a.1*b.den < b.1*a.den) &&
    decide ((horner a cs).1 * (horner b cs).1 < 0)

private theorem alternates_spec {cs : List ℤ} {a b : Probe} (h : alternates cs a b) :
    a.real < b.real ∧
      (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) a.real *
      (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) b.real < 0 := by
  obtain ⟨hab, hv⟩ : a.1*b.den < b.1*a.den ∧ (horner a cs).1 * (horner b cs).1 < 0 := by
    simpa [alternates] using h
  have ha : (0:ℝ) < a.den := by unfold Probe.den; positivity
  have hb : (0:ℝ) < b.den := by unfold Probe.den; positivity
  refine ⟨(div_lt_div_iff₀ ha hb).mpr (by exact_mod_cast hab), ?_⟩
  have hv' : ((horner a cs).1 : ℝ) * (horner b cs).1 < 0 := by exact_mod_cast hv
  rw [(horner_spec a cs).2, (horner_spec b cs).2, mul_mul_mul_comm] at hv'
  have hp : 0 < ((horner a cs).2 : ℝ) * (horner b cs).2 :=
    mul_pos (by exact_mod_cast (horner_spec a cs).1) (by exact_mod_cast (horner_spec b cs).1)
  exact ((mul_neg_iff.mp hv').resolve_right fun hh => (not_lt_of_ge hp.le hh.1)).2

/-- Each open sign-change interval contains a root, in strict order.
This also applies to real spectral parameters and partial lists of intervals. -/
theorem roots_in_brackets {d : ℕ} {p : ℝ[X]} (x : Fin (d+1) → ℝ)
    (brackets : ∀ j : Fin d, x j.castSucc < x j.succ ∧ p.eval (x j.castSucc)*p.eval (x j.succ) < 0) :
    ∃ r : Fin d → ℝ, StrictMono r ∧
      ∀ j, r j ∈ Set.Ioo (x j.castSucc) (x j.succ) ∧ p.eval (r j) = 0 := by
  classical
  have mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun j => (brackets j).1
  have inside (j : Fin d) : ∃ r ∈ Set.Ioo (x j.castSucc) (x j.succ), p.eval r = 0 := by
    obtain ⟨hx, hs⟩ := brackets j
    rcases mul_neg_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Ioo' hx.le p.continuous.continuousOn ⟨hb, ha⟩
    · exact intermediate_value_Ioo hx.le p.continuous.continuousOn ⟨ha, hb⟩
  choose r hinterval hr using inside
  have inc : StrictMono r := by
    intro j k hjk
    exact (hinterval j).2.trans_le ((mono.monotone (show j.succ ≤ k.castSucc from hjk)).trans
      (hinterval k).1.le)
  exact ⟨r, inc, fun j => ⟨hinterval j, hr j⟩⟩

/-- Distinct sign changes exhaust the degree. The endpoints may also straddle zero. -/
theorem splits_and_nodup_of_brackets {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree = d)
    (x : Fin (d+1) → ℝ)
    (brackets : ∀ j : Fin d, x j.castSucc < x j.succ ∧ p.eval (x j.castSucc)*p.eval (x j.succ) < 0) :
    p.Splits ∧ p.roots.Nodup := by
  classical
  obtain ⟨r, inc, hr⟩ := roots_in_brackets x brackets
  let f (i : Fin d) : ↥p.roots.toFinset :=
    ⟨r i, Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hr i).2)⟩
  have inj : Function.Injective f := fun a b hab => inc.injective (congrArg Subtype.val hab)
  have hcard : d ≤ p.roots.toFinset.card := by simpa using Fintype.card_le_of_injective f inj
  have count := le_antisymm (card_roots' p) (hd ▸ hcard.trans (Multiset.toFinset_card_le _))
  refine ⟨splits_iff_card_roots.mpr count, Multiset.toFinset_card_eq_card_iff_nodup.mp ?_⟩
  exact le_antisymm (Multiset.toFinset_card_le _) (count.trans hd ▸ hcard)

/-- One checkable proposition for a certificate independent of the source of its probes. -/
def checkProbes (h i : ℕ) (xs : List Probe) : Bool :=
  let d := 2*h+i
  let cs := coeffRow h i
  xs.length == d+1 && (List.range d).all fun j =>
    alternates cs (xs.getD j (0,0)) (xs.getD (j+1) (0,0))

theorem roots_of_check {h i : ℕ} {xs : List Probe} (hc : checkProbes h i xs) :
    RealRooted (numerator h i) ∧ ((numerator h i).map (Int.castRingHom ℂ)).roots.Nodup := by
  let d := 2*h+i
  let p := (numerator h i).map (Int.castRingHom ℝ)
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr
    (numerator_ne_zero h i)
  have hd : p.natDegree = d := (natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _).trans
    (numerator_natDegree h i)
  have good : ∀ j < d, alternates (coeffRow h i) (xs.getD j (0,0)) (xs.getD (j+1) (0,0)) := by
    simpa [checkProbes, List.all_eq_true, d] using (Bool.and_eq_true_iff.mp hc).2
  obtain ⟨hs, nodup⟩ := splits_and_nodup_of_brackets hp hd (fun j => (xs.getD j.val (0,0)).real) (fun j => by
    have ht := alternates_spec (good j.val j.isLt)
    simpa only [p, coeffRow_spec, eval_map, Fin.val_castSucc, Fin.val_succ] using ht)
  have mapped : p.map Complex.ofRealHom = (numerator h i).map (Int.castRingHom ℂ) := by
    dsimp only [p]
    rw [Polynomial.map_map, show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
      Int.castRingHom ℂ from Subsingleton.elim _ _]
  constructor
  · intro z hz
    rw [← mapped] at hz
    obtain ⟨r, hrz⟩ := hs.mem_range_of_isRoot hp (show _ from hz)
    exact hrz ▸ Complex.ofReal_im r
  · rw [← mapped, hs.roots_map_of_injective Complex.ofReal_injective]
    exact nodup.map Complex.ofReal_injective

theorem realRooted_of_check {h i : ℕ} {xs : List Probe} (hc : checkProbes h i xs) :
    RealRooted (numerator h i) := (roots_of_check hc).1

end GLZ
