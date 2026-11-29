module

public import GLZ.Certificates

/-! An ordered, complete list of negative roots gives disjoint sign-changing
intervals with negative endpoints. These are stable under perturbation at a
finite set of evaluation points, even when the polynomial degree increases. -/

@[expose] public section

namespace GLZ

open Polynomial

private theorem eval_prod_of_roots {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    {r : Fin n → ℝ} (hr : Function.Injective r) (hz : ∀ j, p.eval (r j) = 0) (x : ℝ) :
    p.eval x = p.leadingCoeff * ∏ j, (x-r j) := by
  classical
  let s := Finset.univ.map (⟨r,hr⟩ : Fin n ↪ ℝ)
  have sub : s.val ≤ p.roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (show a ∈ s from ha)
    exact (mem_roots hp).mpr (hz j)
  have count : s.val.card = n := by simp [s]
  have same := Multiset.eq_of_le_of_card_le sub ((card_roots' p).trans (hd.trans count.ge))
  have split : p.Splits := splits_iff_card_roots.mpr (le_antisymm (card_roots' p)
    (hd.trans (by rw [← same,count])))
  rw [split.eval_eq_prod_roots,← same]
  simp [s,Finset.prod,Function.comp_def]

theorem negative_brackets_of_roots {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ n)
    {r : Fin n → ℝ} (hr : StrictMono r) (hn : ∀ j, r j < 0) (hz : ∀ j, p.eval (r j) = 0) :
    ∃ x : Fin (n+1) → ℝ, (∀ j, x j < 0) ∧
      ∀ j : Fin n, x j.castSucc < x j.succ ∧ p.eval (x j.castSucc)*p.eval (x j.succ) < 0 := by
  classical
  cases n with
  | zero => exact ⟨fun _ => -1,by intro; norm_num,Fin.elim0⟩
  | succ n =>
    let R (j : ℕ) := r ⟨min j n,by omega⟩
    have rneg (j : ℕ) : R j < 0 := hn _
    have inc {a b : ℕ} (hb : b ≤ n) (hab : a < b) : R a < R b := by
      apply hr
      change min a n < min b n
      omega
    have value (i : Fin (n+1)) : R i.val = r i := by
      dsimp only [R]
      congr 1
      exact Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))
    let x (j : Fin (n+1+1)) : ℝ :=
      if j.val=0 then R 0-1 else if j.val < n+1 then (R (j.val-1)+R j.val)/2 else R n/2
    have neg (j : Fin (n+1+1)) : x j < 0 := by
      dsimp only [x]
      split <;> first | linarith [rneg 0] | split <;> linarith [rneg (j.val-1),rneg j.val,rneg n]
    have bracket (i : Fin (n+1)) : x i.castSucc < r i ∧ r i < x i.succ := by
      have ih := i.isLt
      rw [← value i]
      simp only [x,Fin.val_castSucc,Fin.val_succ,ih,↓reduceIte,Nat.succ_ne_zero,Nat.add_one_sub_one]
      constructor
      · split
        · rename_i eq
          rw [eq]
          linarith
        · rename_i ne
          linarith [inc (show i.val ≤ n by omega) (show i.val-1 < i.val by omega)]
      · split
        · rename_i lt
          linarith [inc (show i.val+1 ≤ n by omega) (Nat.lt_succ_self i.val)]
        · have eq : i.val = n := by omega
          rw [eq]
          linarith [rneg n]
    have xm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun j => (bracket j).1.trans (bracket j).2
    refine ⟨x,neg,fun i => ⟨(bracket i).1.trans (bracket i).2,?_⟩⟩
    let f (j : Fin (n+1)) := (x i.castSucc-r j)*(x i.succ-r j)
    have fi : f i < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr (bracket i).1) (sub_pos.mpr (bracket i).2)
    have others (j : Fin (n+1)) (hj : j ≠ i) : 0 < f j := by
      rcases lt_or_gt_of_ne hj with lt | lt
      · have left := (bracket j).2.trans_le (xm.monotone (show j.succ ≤ i.castSucc from lt))
        exact mul_pos (sub_pos.mpr left) (sub_pos.mpr (left.trans (xm (show i.castSucc < i.succ from Fin.castSucc_lt_succ))))
      · have right := (xm.monotone (show i.succ ≤ j.castSucc from lt)).trans_lt (bracket j).1
        exact mul_pos_of_neg_of_neg (sub_neg.mpr ((xm (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).trans right)) (sub_neg.mpr right)
    have prod : ∏ j, f j < 0 := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      exact mul_neg_of_neg_of_pos fi (Finset.prod_pos fun j hj => others j (Finset.ne_of_mem_erase hj))
    rw [eval_prod_of_roots hp hd hr.injective hz,eval_prod_of_roots hp hd hr.injective hz,
      mul_mul_mul_comm,← Finset.prod_mul_distrib]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hp)) prod

end GLZ
