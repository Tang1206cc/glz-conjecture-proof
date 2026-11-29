module

public import GLZ.Numerator
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! Root location for the two boundary families, and the reduction from
real-rootedness to negative nonzero roots for every original numerator. -/

@[expose] public section

namespace GLZ

open Polynomial

/-- Real-rootedness uses *all complex zeros* of the integer polynomial. -/
def RealRooted (p : ℤ[X]) : Prop :=
  ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).eval z = 0 → z.im = 0

/-- Conjecture 15 in the original order and deletion indices. -/
def Conjecture15 : Prop := ∀ k i : ℕ, i ≤ k → RealRooted (A k i)

theorem Shape.eval_pos {p : ℤ[X]} {n : ℕ} (hp : Shape p n) {x : ℝ} (hx : 0 < x) :
    0 < p.eval₂ (Int.castRingHom ℝ) x := by
  rw [eval₂_eq_sum_range]
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg _ (pow_nonneg hx.le j)
    change 0 ≤ ((p.coeff j : ℤ) : ℝ)
    exact_mod_cast hp.nonneg j
  · refine ⟨n, Finset.mem_range.mpr ?_, mul_pos ?_ (pow_pos hx n)⟩
    · exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero hp.top.ne')
    · change 0 < ((p.coeff n : ℤ) : ℝ)
      exact_mod_cast hp.top

private theorem real_part_nonpos {p : ℤ[X]} {n : ℕ} (hp : Shape p n)
    {z : ℂ} (hz : (p.map (Int.castRingHom ℂ)).eval z = 0) (hi : z.im = 0) :
    z.re ≤ 0 := by
  by_contra! h
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hi.symm)
  have hreal := hp.eval_pos h
  have heval : ((p.eval₂ (Int.castRingHom ℝ) z.re : ℝ) : ℂ) =
      (p.map (Int.castRingHom ℂ)).eval z := by
    have e := Polynomial.hom_eval₂ p (Int.castRingHom ℝ) Complex.ofRealHom z.re
    rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _] at e
    rw [eval_map]
    exact e.trans (congrArg (fun x => p.eval₂ _ x) he)
  exact hreal.ne' (Complex.ofReal_eq_zero.mp (heval.trans hz))

theorem nonzero_root_negative {h i : ℕ} (hr : RealRooted (numerator h i))
    {z : ℂ} (hz : ((numerator h i).map (Int.castRingHom ℂ)).eval z = 0) (hn : z ≠ 0) :
    z.im = 0 ∧ z.re < 0 := by
  have hi := hr z hz
  refine ⟨hi, lt_of_le_of_ne (real_part_nonpos (numerator_shape h i) hz hi) ?_⟩
  intro hre
  exact hn (Complex.ext hre hi)

private theorem term_neg {z r : ℂ} (hz : z.im ≠ 0) (hi : r.im = 0) (hr : r.re ≤ 0) :
    z.im * ((1-z)/(z-r)).im < 0 := by
  have hn : 0 < Complex.normSq (z-r) := Complex.normSq_pos.mpr (by
    intro h; exact hz (sub_eq_zero.mp h ▸ hi))
  rw [Complex.div_im, ← sub_div, ← mul_div_assoc]
  apply div_neg_of_neg_of_pos _ hn
  simp only [Complex.sub_im, Complex.one_im, Complex.sub_re, Complex.one_re, hi, sub_zero]
  nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_lt hr zero_lt_one)) (sq_pos_of_ne_zero hz)]

private theorem sum_terms_neg {z : ℂ} (hz : z.im ≠ 0) (s : Multiset ℂ)
    (hs : ∀ r ∈ s, r.im = 0 ∧ r.re ≤ 0) :
    (s = 0 ∨ z.im * ((s.map (fun r => (1-z)/(z-r))).sum).im < 0) := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | @cons r s ih =>
    have hr := hs r (Multiset.mem_cons_self ..)
    have hrt := term_neg hz hr.1 hr.2
    have ht := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    right
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im, mul_add]
    rcases ht with rfl | ht
    · simpa using hrt
    · linarith

/-- The polar derivative used in the insertion recurrence preserves reality
of all zeros for a polynomial whose zeros are nonpositive. -/
theorem realRooted_step {p : ℤ[X]} {n d : ℕ} (hp : Shape p n) (hr : RealRooted p)
    (hd : 0 < d) : RealRooted (eulerStep d p) := by
  intro z hz
  by_contra hi
  let q := p.map (Int.castRingHom ℂ)
  have hpz : q.eval z ≠ 0 := fun h => hi (hr z h)
  have hz0 : z ≠ 0 := fun h => hi (h ▸ rfl)
  have hz' : z * ((1-z) * q.derivative.eval z + (d:ℂ) * q.eval z) = 0 := by
    simpa [q, eulerStep, derivative_map] using hz
  have hs := (IsAlgClosed.splits q).eval_derivative_eq_eval_mul_sum hpz
  rw [hs] at hz'
  have hprod : ((1-z) * (q.roots.map (fun r => 1/(z-r))).sum + d) * q.eval z = 0 := by
    have h := (mul_eq_zero.mp hz').resolve_left hz0
    linear_combination h
  have he := (mul_eq_zero.mp hprod).resolve_right hpz
  rw [← Multiset.sum_map_mul_left] at he
  simp only [mul_one_div] at he
  have hall (r : ℂ) (h : r ∈ q.roots) : r.im = 0 ∧ r.re ≤ 0 := by
    have hev := (Polynomial.isRoot_of_mem_roots h : q.eval r = 0)
    exact ⟨hr r hev, real_part_nonpos hp hev (hr r hev)⟩
  rcases sum_terms_neg hi q.roots hall with hempty | hneg
  · simp [hempty, hd.ne'] at he
  · have hh := congrArg Complex.im he
    simp at hh
    rw [hh, mul_zero] at hneg
    exact lt_irrefl _ hneg

private theorem realRooted_one : RealRooted 1 := by simp [RealRooted]

theorem all_retained (h : ℕ) : RealRooted (numerator h 0) := by
  induction h with
  | zero => simpa [numerator] using realRooted_one
  | succ h ih =>
    rw [numerator, retain]
    exact realRooted_step ((numerator_shape h 0).step (by omega))
      (realRooted_step (numerator_shape h 0) ih (by omega)) (by omega)

theorem all_deleted (i : ℕ) : RealRooted (numerator 0 i) := by
  induction i with
  | zero => simpa [numerator] using realRooted_one
  | succ i ih =>
    rw [numerator, deleteBar]
    exact realRooted_step (numerator_shape 0 i) ih (by omega)

end GLZ
