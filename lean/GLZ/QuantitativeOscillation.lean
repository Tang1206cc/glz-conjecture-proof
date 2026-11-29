module

public import GLZ.QuantitativePeak
public import GLZ.UniformOscillation

@[expose] public section

namespace GLZ

/-- An explicit uniform lower bound growing at least at cube-root order. -/
theorem pencil_negative_count_of_cubic_bound {K N : ℕ}
    (H : (K+1)*(2*(K+1)+1)*(K+3) ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    ∃ root : Fin K → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  have npos : 0 < N := lt_of_lt_of_le (by positivity) H
  apply pencil_negative_count_of_small_tails npos _ hc
  intro j
  have b : j.val+1 ≤ K+1 := j.isLt
  exact DiscretePeak.negligible_of_cubic (Nat.zero_lt_succ _) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) H)

theorem pencil_four_negative_roots {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    ∃ root : Fin 4 → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 :=
  pencil_negative_count_of_cubic_bound (by omega) hc

end GLZ
