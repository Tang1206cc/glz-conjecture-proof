module

public import GLZ.ReflectedSeries
public import Mathlib.Algebra.Polynomial.Reverse

/-! Reverse each finite node product at its prescribed degree. The resulting
coefficient formula is the algebraic input to the exterior Gamma integrals. -/

@[expose] public section

namespace GLZ

open Polynomial Finset
open scoped Polynomial

noncomputable def normalizedFactor (c t : ℝ) : ℝ[X] :=
  1-C (1/(c*t))*X-C (1/(c*t^2))*X^2

noncomputable def normalizedNode (c : ℝ) (m : ℕ) : ℝ[X] :=
  ∏ j ∈ range m, normalizedFactor c ((j:ℝ)+1)

private theorem reflectedFactor_degree (c t : ℝ) : (reflectedFactor c t).natDegree ≤ 2 := by
  unfold reflectedFactor
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le (by simp)
    exact (natDegree_mul_le.trans (by simp))
  · exact (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add]))

theorem reflectedNode_natDegree_le (c : ℝ) (m : ℕ) :
    (reflectedNode c m).natDegree ≤ 2*m := by
  induction m with
  | zero => simp [reflectedNode]
  | succ m ih =>
    rw [reflectedNode, prod_range_succ, ← reflectedNode]
    have h := reflectedFactor_degree c ((m:ℝ)+1)
    exact natDegree_mul_le.trans (by omega)

private theorem reflectedFactor_reflect {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    (reflectedFactor c t).reflect 2 = C (-(c*t^2))*normalizedFactor c t := by
  have linear : (C t*X : ℝ[X]).reflect 2 = C t*X := by
    calc
      _ = (C t*X^1 : ℝ[X]).reflect 2 := by rw [pow_one]
      _ = _ := by rw [reflect_C_mul_X_pow, revAt_le (by decide : 1 ≤ 2)]; norm_num
  have quadratic : (C (c*t^2)*X^2 : ℝ[X]).reflect 2 = C (c*t^2) := by
    rw [reflect_C_mul_X_pow, revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one]
  rw [reflectedFactor, reflect_sub, reflect_add, reflect_one, linear, quadratic]
  -- The two fractions are now multiplied by the extracted leading coefficient.
  have h₁ : (-(c*t^2))*(1/(c*t)) = -t := by field_simp
  have h₂ : (-(c*t^2))*(1/(c*t^2)) = -1 := by field_simp
  simp only [normalizedFactor, mul_sub, mul_one, ← mul_assoc, ← map_mul, h₁, h₂]
  simp only [map_neg, map_one, neg_one_mul]
  ring

/-- Reversal at degree 2m moves the leading coefficient of every factor
outside the product. -/
theorem reflectedNode_reflect {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    (reflectedNode c m).reflect (2*m) =
      C ((-c)^m*((m.factorial:ℕ):ℝ)^2)*normalizedNode c m := by
  induction m with
  | zero => simp [reflectedNode,normalizedNode,reflect_one]
  | succ m ih =>
    have e : 2*(m+1) = 2*m+2 := by omega
    have next : normalizedNode c (m+1) =
        normalizedNode c m * normalizedFactor c ((m:ℝ)+1) := prod_range_succ _ _
    rw [reflectedNode, prod_range_succ, ← reflectedNode, e,
      reflect_mul _ _ (reflectedNode_natDegree_le c m) (reflectedFactor_degree c ((m:ℝ)+1)),
      ih, reflectedFactor_reflect hc (by positivity), next,
      pow_succ (-c), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_pow]
    have sc : (-c)^m * (-c) * (((m:ℝ)+1)^2*(m.factorial:ℝ)^2) =
        ((-c)^m*(m.factorial:ℝ)^2)*(-(c*((m:ℝ)+1)^2)) := by ring
    rw [sc, map_mul Polynomial.C ((-c)^m*(m.factorial:ℝ)^2) (-(c*((m:ℝ)+1)^2))]
    ring

theorem reflectedNode_coefficient {c : ℝ} (hc : c ≠ 0) {m n : ℕ} (hn : n ≤ 2*m) :
    (reflectedNode c m).coeff n =
      ((-c)^m*(m.factorial:ℝ)^2)*(normalizedNode c m).coeff (2*m-n) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (2*m-n)) (reflectedNode_reflect hc m)
  rwa [coeff_reflect, revAt_le (Nat.sub_le ..), show 2*m-(2*m-n) = n by omega,
    coeff_C_mul] at h

end GLZ
