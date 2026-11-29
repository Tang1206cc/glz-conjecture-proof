module

public import GLZ.Extraction
public import GLZ.Finite
public import GLZ.Negative
public import GLZ.PositiveEdge
import Mathlib.Analysis.Polynomial.Order

/-! Assembly in the original indices. Each unverified input of the manuscript
appears explicitly as a hypothesis of the conditional assembly theorem. -/

@[expose] public section

namespace GLZ

open Polynomial

private theorem reduced_degree_on_diagonal (N h : ℕ) (hh : h ≤ N/2) :
    (reduced h (N-2*h)).natDegree = N-1 := by
  rw [reduced, natDegree_divX_eq_natDegree_tsub_one, numerator_natDegree]
  omega

private theorem pencil_top (N : ℕ) (hN : 0 < N) (c : ℝ) (hc : c ≠ 0) :
    (pencil N c).natDegree = N-1+N/2 ∧
    (pencil N c).leadingCoeff = ((reduced (N/2) (N-2*(N/2))).leadingCoeff:ℝ) * (-c)^(N/2) := by
  let d := N/2
  let term (h : ℕ) := (reduced h (N-2*h)).map (Int.castRingHom ℝ) * (C c * (1-X))^h
  have hlin : (C c * (1-X) : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hc, natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]
  have hnlin := ne_zero_of_natDegree_gt (show 0 < (C c * (1-X) : ℝ[X]).natDegree by omega)
  have hd (h : ℕ) (hh : h ≤ d) : (term h).natDegree = N-1+h := by
    have he : 0 < h+(N-2*h) := by dsimp [d] at hh; omega
    have hr : reduced h (N-2*h) ≠ 0 := by
      intro hz
      simpa [hz] using (reduced_shape _ _ he).top
    dsimp only [term]
    rw [natDegree_mul ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr hr)
      (pow_ne_zero _ hnlin), natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)),
      reduced_degree_on_diagonal _ _ hh, natDegree_pow, hlin, mul_one]
  have leading : (term d).leadingCoeff = ((reduced d (N-2*d)).leadingCoeff:ℝ) * (-c)^d := by
    have lin : (1-X : ℝ[X]).leadingCoeff = -1 := by
      rw [leadingCoeff_sub_of_degree_lt' (by simp), leadingCoeff_X]
    simp only [term, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C, lin,
      leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) (Int.cast_injective (α := ℝ)), mul_neg, mul_one]
    rfl
  rw [pencil_eq_sum]
  change (∑ h ∈ Finset.range (d+1), term h).natDegree = N-1+d ∧
    (∑ h ∈ Finset.range (d+1), term h).leadingCoeff = ((reduced d (N-2*d)).leadingCoeff:ℝ) * (-c)^d
  rw [Finset.sum_range_succ]
  by_cases h0 : d = 0
  · simpa only [h0, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero] using
      And.intro (hd d le_rfl) leading
  have hb : (∑ h ∈ Finset.range d, term h).natDegree ≤ N-1+(d-1) := by
    apply natDegree_sum_le_of_forall_le
    intro h hh
    have hj := Finset.mem_range.mp hh
    rw [hd _ (by omega)]
    omega
  have lt : (∑ h ∈ Finset.range d, term h).natDegree < (term d).natDegree := by
    rw [hd _ le_rfl]; omega
  rw [natDegree_add_eq_right_of_natDegree_lt lt, leadingCoeff_add_of_degree_lt (degree_lt_degree lt),
    hd _ le_rfl, leading]
  exact ⟨rfl,rfl⟩

theorem pencil_degree (N : ℕ) (hN : 0 < N) (c : ℝ) (hc : c ≠ 0) :
    (pencil N c).natDegree = N-1+N/2 := (pencil_top N hN c hc).1

theorem pencil_leadingCoeff (N : ℕ) (hN : 0 < N) (c : ℝ) (hc : c ≠ 0) :
    (pencil N c).leadingCoeff = ((reduced (N/2) (N-2*(N/2))).leadingCoeff:ℝ) * (-c)^(N/2) :=
  (pencil_top N hN c hc).2

theorem pencil_zero_splits (N : ℕ) (hN : 0 < N) : (pencil N 0).Splits := by
  have he : pencil N 0 = (reduced 0 N).map (Int.castRingHom ℝ) := by
    rw [pencil_eq_sum, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [he]
  apply Splits.of_splits_map_of_injective (i := Complex.ofRealHom)
    Complex.ofReal_injective (IsAlgClosed.splits _)
  intro z hz
  have hr := (isRoot_of_mem_roots hz : (_ : ℂ[X]).eval z = 0)
  rw [Polynomial.map_map, show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _] at hr
  have h := all_deleted N z (by
    rw [← X_mul_reduced 0 N (by omega), Polynomial.map_mul, eval_mul, hr, mul_zero])
  exact ⟨z.re, Complex.ext rfl (by simpa using h.symm)⟩

/-- The complete closed negative parameter half-line in every positive order. -/
theorem pencil_nonpos_splits {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : c ≤ 0) : (pencil N c).Splits := by
  rcases lt_or_eq_of_le hc with hc | rfl
  · exact pencil_negative_splits N hN hc
  · exact pencil_zero_splits N hN

/-- The full real interval [0,1] is zero-free for every nonnegative spectral
parameter, in all positive degrees. -/
theorem pencil_pos_on_unit_interval {N : ℕ} (hN : 0 < N) {c x : ℝ} (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 < (pencil N c).eval x := by
  have hterm (h : ℕ) (hh : h < N/2+1) :
      0 < ((reduced h (N-2*h)).map (Int.castRingHom ℝ)).eval x := by
    have hk : 0 < h+(N-2*h) := by omega
    rcases eq_or_lt_of_le hx with he | he
    · subst x
      rw [← coeff_zero_eq_eval_zero, coeff_map, reduced_constant _ _ hk]
      change 0 < (((h+(N-2*h)).choose (N-2*h) : ℕ) : ℝ)
      exact_mod_cast Nat.choose_pos (show N-2*h ≤ h+(N-2*h) by omega)
    · rw [eval_map]
      exact (reduced_shape h (N-2*h) hk).eval_pos he
  rw [pencil_eq_sum, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X]
  apply Finset.sum_pos'
  · intro h hh
    exact mul_nonneg (hterm h (Finset.mem_range.mp hh)).le
      (pow_nonneg (mul_nonneg hc (sub_nonneg.mpr hx1)) _)
  · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using hterm 0 (by omega)⟩

/-- For a positive parameter the pencil is positive on the whole interval
from zero to the positive turning point, including both endpoints. -/
theorem pencil_pos_through_turn {N : ℕ} (hN : 0 < N) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (ht : x ≤ 1 + 1/(4*c)) : 0 < (pencil N c).eval x := by
  rcases le_or_gt x 1 with h | h
  · exact pencil_pos_on_unit_interval hN hc.le hx h
  · exact pencil_pos_to_turn hN hc h ht

private theorem top_reduced_pos (N : ℕ) (hN : 0 < N) :
    0 < ((reduced (N/2) (N-2*(N/2))).leadingCoeff : ℝ) := by
  exact_mod_cast (show 0 < (reduced (N/2) (N-2*(N/2))).leadingCoeff by
    rw [leadingCoeff, reduced_degree_on_diagonal N (N/2) le_rfl]
    simpa only [show 2*(N/2)+(N-2*(N/2))-1 = N-1 by omega] using
      (reduced_shape (N/2) (N-2*(N/2)) (by omega)).top)

private theorem root_to_right {p : ℝ[X]} {x : ℝ} (hv : 0 < p.eval x) (hl : p.leadingCoeff < 0) :
    ∃ y, x < y ∧ p.eval y = 0 := by
  by_contra! hn
  have hall (y : ℝ) (hy : p.IsRoot y) : y < x := by
    rcases lt_trichotomy y x with h | rfl | h
    · exact h
    · exact (hv.ne' hy).elim
    · exact (hn y h hy).elim
  exact (not_lt_of_ge hv.le) (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hall hl.le)

/-- In the odd-parity case the sign at infinity already forces a spectral
root strictly beyond the turning point, for every positive parameter. -/
theorem pencil_root_beyond_turn_of_odd {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (odd : Odd (N/2)) : ∃ x : ℝ, 1+1/(4*c) < x ∧ (pencil N c).eval x = 0 := by
  let turn := 1+1/(4*c)
  have ht : 0 < (pencil N c).eval turn := pencil_pos_through_turn hN hc (by dsimp [turn]; positivity) le_rfl
  have hl : (pencil N c).leadingCoeff < 0 := by
    rw [pencil_leadingCoeff _ hN _ hc.ne', odd.neg_pow]
    exact mul_neg_of_pos_of_neg (top_reduced_pos N hN) (neg_lt_zero.mpr (pow_pos hc _))
  exact root_to_right ht hl

/-- The sign at negative infinity forces a negative spectral root in each
positive even order, uniformly over the positive parameters. -/
theorem pencil_negative_root_of_even {N : ℕ} (hN : 0 < N) (even : Even N)
    {c : ℝ} (hc : 0 < c) : ∃ x : ℝ, x < 0 ∧ (pencil N c).eval x = 0 := by
  let p := (pencil N c).comp (-X)
  have he : Odd (N-1) := by obtain ⟨a,ha⟩ := even; exact ⟨a-1,by omega⟩
  have h0 : 0 < p.eval 0 := by
    simpa [p] using pencil_pos_on_unit_interval (x := 0) hN hc.le (by norm_num) (by norm_num)
  have hl : p.leadingCoeff < 0 := by
    rw [show p.leadingCoeff = (pencil N c).leadingCoeff * (-1)^(pencil N c).natDegree by simp [p,mul_comm],
      pencil_degree _ hN _ hc.ne', pencil_leadingCoeff _ hN _ hc.ne', pow_add, he.neg_one_pow]
    rcases (N/2).even_or_odd with hd | hd
    · rw [hd.neg_pow, hd.neg_one_pow]
      nlinarith [mul_pos (top_reduced_pos N hN) (pow_pos hc (N/2))]
    · rw [hd.neg_pow, hd.neg_one_pow]
      nlinarith [mul_pos (top_reduced_pos N hN) (pow_pos hc (N/2))]
  obtain ⟨y,hy,hr⟩ := root_to_right h0 hl
  exact ⟨-y,neg_lt_zero.mpr hy,by simpa [p] using hr⟩

/-- Distinct roots on opposite sides exhaust the degree, including multiplicity. -/
theorem pencil_root_counts_of_candidates {N : ℕ} (hN : 0 < N) {c turn : ℝ} (hc : 0 < c) (ht : 0 ≤ turn)
    (neg : Fin (N-1) → ℝ) (pos : Fin (N/2) → ℝ)
    (hn : Function.Injective neg) (hp : Function.Injective pos)
    (hnr : ∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0)
    (hpr : ∀ j, turn < pos j ∧ (pencil N c).eval (pos j) = 0) :
    (pencil N c).Splits ∧ (pencil N c).roots.Nodup ∧
      ((pencil N c).roots.toFinset.filter (· < 0)).card = N-1 ∧
      ((pencil N c).roots.toFinset.filter (turn < ·)).card = N/2 := by
  classical
  let p := pencil N c
  have hne : p ≠ 0 := by
    intro he
    have hh := pencil_at_one_pos N hN c
    change 0 < p.eval 1 at hh
    simp [he] at hh
  let L := Finset.univ.map (⟨neg,hn⟩ : Fin (N-1) ↪ ℝ)
  let R := Finset.univ.map (⟨pos,hp⟩ : Fin (N/2) ↪ ℝ)
  have hL {x : ℝ} (hx : x ∈ L) : x < 0 ∧ p.eval x = 0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    exact hnr j
  have hR {x : ℝ} (hx : x ∈ R) : turn < x ∧ p.eval x = 0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    exact hpr j
  have dis : Disjoint L R := Finset.disjoint_left.mpr fun _ hl hr =>
    (not_lt_of_ge (ht.trans (hR hr).1.le)) (hL hl).1
  have sub : L ∪ R ⊆ p.roots.toFinset := by
    intro x h
    rw [Multiset.mem_toFinset,mem_roots hne]
    rcases Finset.mem_union.mp h with hl | hr
    · exact (hL hl).2
    · exact (hR hr).2
  have lc : L.card = N-1 := by simp [L]
  have rc : R.card = N/2 := by simp [R]
  have both : (L ∪ R).card = p.natDegree := by
    rw [Finset.card_union_of_disjoint dis,lc,rc,pencil_degree N hN c hc.ne']
  have low : p.natDegree ≤ p.roots.toFinset.card := both ▸ Finset.card_le_card sub
  have high := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  have e : L ∪ R = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le sub (high.trans both.ge)
  have rootsCard : p.roots.card = p.natDegree :=
    le_antisymm (card_roots' p) (low.trans (Multiset.toFinset_card_le _))
  have nodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    ((le_antisymm high low).trans rootsCard.symm)
  have fL : (p.roots.toFinset.filter (· < 0)) = L := by
    rw [← e,Finset.filter_union,Finset.filter_true_of_mem (fun _ hx => (hL hx).1),
      Finset.filter_false_of_mem (fun _ hx => not_lt_of_ge (ht.trans (hR hx).1.le)),
      Finset.union_empty]
  have fR : (p.roots.toFinset.filter (turn < ·)) = R := by
    rw [← e,Finset.filter_union,
      Finset.filter_false_of_mem (fun _ hx => not_lt_of_ge ((hL hx).1.le.trans ht)),
      Finset.filter_true_of_mem (fun _ hx => (hR hx).1),Finset.empty_union]
  exact ⟨splits_iff_card_roots.mpr rootsCard,nodup,fL ▸ lc,fR ▸ rc⟩

theorem pencil_splits_of_counts {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (neg : Fin (N-1) → ℝ) (pos : Fin (N/2) → ℝ)
    (hn : Function.Injective neg) (hp : Function.Injective pos)
    (hnr : ∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0)
    (hpr : ∀ j, 0 < pos j ∧ (pencil N c).eval (pos j) = 0) :
    (pencil N c).Splits :=
  (pencil_root_counts_of_candidates hN hc le_rfl neg pos hn hp hnr hpr).1

/-- The remaining finite interior and the positive-parameter root counts suffice.
Both remaining mathematical inputs are explicit hypotheses. -/
theorem conjecture15_of_diagonal_bounds
    (finite : ∀ h i : ℕ, 0 < h → 0 < i → 16 < h+i → 2*h+i < 400 → RealRooted (numerator h i))
    (positive : ∀ N : ℕ, 400 ≤ N → ∀ c : ℝ, 0 < c →
      ∃ (neg : Fin (N-1) → ℝ) (pos : Fin (N/2) → ℝ),
        Function.Injective neg ∧ Function.Injective pos ∧
        (∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0) ∧
        (∀ j, 0 < pos j ∧ (pencil N c).eval (pos j) = 0)) :
    Conjecture15 := by
  intro k i hi
  by_cases hk : k = 0
  · have : i = 0 := by omega
    subst k i
    exact all_deleted 0
  let h := k-i
  change RealRooted (numerator h i)
  have hsum : 0 < h+i := by dsimp [h]; omega
  by_cases hsmall : 2*h+i < 400
  · by_cases hb : k ≤ 16
    · exact realRooted_through_16 k i hb hi
    by_cases h0 : h = 0
    · rw [h0]; exact all_deleted i
    by_cases i0 : i = 0
    · rw [i0]; exact all_retained h
    exact finite h i (by omega) (by omega) (by dsimp [h]; omega) hsmall
  · apply realRooted_of_pencils h i hsum
    intro c
    rcases le_or_gt c 0 with hc | hc
    · exact pencil_nonpos_splits (by omega) hc
    · obtain ⟨neg,pos,hn,hp,hnr,hpr⟩ := positive (2*h+i) (by omega) c hc
      exact pencil_splits_of_counts (by omega) hc neg pos hn hp hnr hpr

/-- A list of strictly alternating evaluations of a particular real polynomial. -/
structure SignProbes (p : ℝ[X]) (d : ℕ) where
  point : Fin (d+1) → ℝ
  signs : ∀ j : Fin d, point j.castSucc < point j.succ ∧
    p.eval (point j.castSucc) * p.eval (point j.succ) < 0

/-- Sign estimates on the two spectral intervals suffice in the positive
parameter region, with the positive probes starting at or beyond the turn. -/
theorem conjecture15_of_sign_probes
    (finite : ∀ h i : ℕ, 0 < h → 0 < i → 16 < h+i → 2*h+i < 400 → RealRooted (numerator h i))
    (positive : ∀ N : ℕ, 400 ≤ N → ∀ c : ℝ, 0 < c →
      ∃ (neg : SignProbes (pencil N c) (N-1)) (pos : SignProbes (pencil N c) (N/2)),
        (∀ j, neg.point j ≤ 0) ∧ (∀ j, 1+1/(4*c) ≤ pos.point j)) : Conjecture15 := by
  apply conjecture15_of_diagonal_bounds finite
  intro N hN c hc
  obtain ⟨neg,pos,hn,hp⟩ := positive N hN c hc
  obtain ⟨r,hr,er⟩ := roots_in_brackets neg.point neg.signs
  obtain ⟨s,hs,es⟩ := roots_in_brackets pos.point pos.signs
  have hturn : 0 < 1+1/(4*c) := by positivity
  exact ⟨r,s,hr.injective,hs.injective,
    fun j => ⟨(er j).1.2.trans_le (hn _),(er j).2⟩,
    fun j => ⟨(hturn.trans_le (hp _)).trans (es j).1.1,(es j).2⟩⟩

/-- Original conclusion, including the multiplicity at the origin. -/
theorem root_location_of_realRooted {k i : ℕ} (hk : 0 < k) (hi : i ≤ k)
    (rr : RealRooted (A k i)) :
    ((A k i).map (Int.castRingHom ℂ)).rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, ((A k i).map (Int.castRingHom ℂ)).eval z = 0 → z ≠ 0 → z.im = 0 ∧ z.re < 0 :=
  ⟨A_zero_simple k i hk hi, fun _ hz hn => nonzero_root_negative rr hz hn⟩

theorem root_location_through_16 {k i : ℕ} (hk : 0 < k) (hb : k ≤ 16) (hi : i ≤ k) :
    ((A k i).map (Int.castRingHom ℂ)).rootMultiplicity 0 = 1 ∧
      ∀ z : ℂ, ((A k i).map (Int.castRingHom ℂ)).eval z = 0 → z ≠ 0 → z.im = 0 ∧ z.re < 0 :=
  root_location_of_realRooted hk hi (realRooted_through_16 k i hb hi)

end GLZ
