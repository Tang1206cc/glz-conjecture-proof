module

public import GLZ.Assembly
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Order

/-! Oscillation of the spectral pencil from the common endpoints of the Möbius
recursion. These estimates are uniform in the spectral parameter. -/

@[expose] public section

namespace GLZ

open Polynomial Set

private theorem negative_derivative_between_zeros {g : ℝ[X]} (hg : g ≠ 0)
    (h0 : g.eval 0 = 0) (h1 : g.eval 1 = 0) :
    ∃ s ∈ Ioo (0:ℝ) 1, g.derivative.eval s < 0 := by
  by_contra! h
  have hm : MonotoneOn (fun x => g.eval x) (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) g.continuous.continuousOn
      (fun x _ => (g.hasDerivAt x).hasDerivWithinAt) (by simpa only [interior_Icc] using h)
  apply hg
  apply g.eq_zero_of_infinite_isRoot
  apply (Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono
  intro s hs
  have h₀ := hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) ⟨hs.1.le,hs.2.le⟩ hs.1.le
  have h₁ := hm ⟨hs.1.le,hs.2.le⟩ (show (1:ℝ) ∈ Icc 0 1 by norm_num) hs.2.le
  exact le_antisymm (h1 ▸ h₁) (h0 ▸ h₀)

private theorem mobius_second_ne_zero (n : ℕ) (c : ℝ) : (mobiusPair c n).2 ≠ 0 := by
  intro hg
  have h := mobiusClear_pair (n+1) (by omega) c
  have hf : (mobiusPair c (n+1)).1 = 0 := by simp [mobiusPair, mobiusEuler, hg]
  rw [hf] at h
  have hp : pencil (n+1) c = 0 := by simpa [mobiusClear] using h.symm
  have hh := pencil_at_one_pos (n+1) (by omega) c
  simp [hp] at hh

/-- Every spectral parameter and every order at least two has a strictly
negative pencil evaluation somewhere on the negative real axis. -/
theorem pencil_negative_value {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    ∃ x : ℝ, x < 0 ∧ (pencil N c).eval x < 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1+1 := ⟨N-2,by omega⟩
  let g := (mobiusPair c (n+1)).2
  have h0 : g.eval 0 = 0 := by simp [g, mobiusPair, mobiusEuler]
  have h1 : g.eval 1 = 0 := by simp [g, mobiusPair, mobiusEuler]
  obtain ⟨s,hs,hg⟩ := negative_derivative_between_zeros (mobius_second_ne_zero (n+1) c) h0 h1
  let x := 1-1/s
  have hx : x < 0 := sub_neg.mpr ((one_lt_div hs.1).mpr (by simpa using hs.2))
  have he : (1-x)*s = 1 := by dsimp [x]; rw [sub_sub_cancel, div_mul_cancel₀ _ hs.1.ne']
  have hf : 0 < ((mobiusPair c (n+1+1)).1).eval s := by
    change 0 < (X * (X*(X-1)*g.derivative)).eval s
    simp only [eval_mul, eval_X, eval_sub, eval_one]
    exact mul_pos hs.1 (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2)) hg)
  have h := mobiusPair_eval (n := n+1+1) (by omega) c x s he
  simp only [coe_aeval_eq_eval] at h
  have hp : 0 < x * (pencil (n+1+1) c).eval x := by
    rw [h]
    exact mul_pos (pow_pos (by linarith : (0:ℝ) < 1-x) _) hf
  exact ⟨x,hx,(mul_pos_iff.mp hp).resolve_left (fun h => hx.not_gt h.1) |>.2⟩

/-- At least one strictly negative root for every nonnegative parameter,
including odd orders. -/
theorem pencil_has_negative_root {N : ℕ} (hN : 2 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    ∃ x : ℝ, x < 0 ∧ (pencil N c).eval x = 0 := by
  obtain ⟨x,hx,hv⟩ := pencil_negative_value hN c
  have h0 := pencil_pos_on_unit_interval (x := 0) (by omega : 0 < N) hc le_rfl (by norm_num)
  obtain ⟨z,hz,he⟩ := intermediate_value_Ioo hx.le (pencil N c).continuous.continuousOn ⟨hv,h0⟩
  exact ⟨z,hz.2,he⟩

/-- Odd orders at least three have two different strictly negative spectral
roots. The point with negative value lies strictly between them. -/
theorem pencil_two_negative_roots_of_odd {N : ℕ} (hN : 3 ≤ N) (odd : Odd N)
    {c : ℝ} (hc : 0 < c) :
    ∃ a b : ℝ, a < b ∧ b < 0 ∧ (pencil N c).eval a = 0 ∧ (pencil N c).eval b = 0 := by
  obtain ⟨x,hx,hv⟩ := pencil_negative_value (by omega : 2 ≤ N) c
  have h0 := pencil_pos_on_unit_interval (x := 0) (by omega : 0 < N) hc.le le_rfl (by norm_num)
  obtain ⟨b,hb,heb⟩ := intermediate_value_Ioo hx.le (pencil N c).continuous.continuousOn ⟨hv,h0⟩
  let q := (pencil N c).comp (-X)
  have he : Even (N-1) := by obtain ⟨a,h⟩ := odd; exact ⟨a,by omega⟩
  have hl : 0 < q.leadingCoeff := by
    have hpos : 0 < ((reduced (N/2) (N-2*(N/2))).leadingCoeff : ℝ) := by
      have ht := (reduced_shape (N/2) (N-2*(N/2)) (by omega : 0 < N/2+(N-2*(N/2)))).top
      dsimp only [Polynomial.leadingCoeff]
      rw [reduced, natDegree_divX_eq_natDegree_tsub_one, numerator_natDegree]
      exact_mod_cast ht
    rw [show q.leadingCoeff = (pencil N c).leadingCoeff * (-1)^(pencil N c).natDegree by simp [q,mul_comm],
      pencil_degree _ (by omega) _ hc.ne', pencil_leadingCoeff _ (by omega) _ hc.ne', pow_add, he.neg_one_pow,
      one_mul, mul_assoc, ← mul_pow]
    simpa using mul_pos hpos (pow_pos hc (N/2))
  have hq : q.eval (-x) < 0 := by simpa [q] using hv
  have hex : ∃ t, -x < t ∧ q.IsRoot t := by
    by_contra! hn
    have hh (t : ℝ) (ht : q.IsRoot t) : t ≤ -x := by
      by_contra! hh
      exact hn t hh ht
    exact hq.not_ge (zero_le_eval_of_roots_le_of_leadingCoeff_nonneg hh hl.le)
  obtain ⟨t,ht,het⟩ := hex
  exact ⟨-t,b,(by linarith : -t < x).trans hb.1,hb.2,by simpa [q,IsRoot] using het,heb⟩

end GLZ
