module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The geometric upper-ray modes and their odd-frequency weights have
explicit bounds in terms of the positive damping parameter. -/

@[expose] public section

namespace GLZ.WaveNodes

theorem geometric_odd_bounds {α : ℝ} (hα : 0 < α) :
    let q := Real.exp (-α)
    let u := 1+α⁻¹
    Summable (fun k : ℕ => q^k) ∧ Summable (fun k : ℕ => (2*(k:ℝ)+1)*q^k) ∧
      (∑' k : ℕ, q^k) ≤ u ∧ (∑' k : ℕ, (2*(k:ℝ)+1)*q^k) ≤ u+2*u^2 := by
  let q := Real.exp (-α)
  let u := 1+α⁻¹
  have qp : 0 < q := Real.exp_pos _
  have q₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have d := sub_pos.mpr q₁
  have iP : 0 < (1-q)⁻¹ := inv_pos.mpr d
  have s₀ : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one qp.le q₁
  have e₀ : (∑' k : ℕ, q^k) = (1-q)⁻¹ := tsum_geometric_of_lt_one qp.le q₁
  have Q : ‖q‖ < 1 := by rw [Real.norm_of_nonneg qp.le]; exact q₁
  have h₁ := hasSum_descFactorial_mul_geometric_of_norm_lt_one 1 Q
  have e₁ : HasSum (fun k : ℕ => (k:ℝ)*q^k) (q/(1-q)^2) := by
    simpa only [Nat.descFactorial_one,Nat.factorial_one,Nat.cast_one,pow_one,one_mul] using h₁
  have o : Summable (fun k : ℕ => (2*(k:ℝ)+1)*q^k) := by
    simpa only [add_mul,one_mul,mul_assoc] using (e₁.summable.mul_left 2).add s₀
  have eq : (∑' k : ℕ, (2*(k:ℝ)+1)*q^k) = 2*(q/(1-q)^2)+(1-q)⁻¹ := by
    simp_rw [add_mul,one_mul,mul_assoc]
    rw [(e₁.summable.mul_left (2:ℝ)).tsum_add s₀,tsum_mul_left,e₁.tsum_eq,e₀]
  have v : (1-q)⁻¹ ≤ u := by
    have a : (1+α)*q ≤ 1 := by
      have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp α) qp.le
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at e
      linarith only [e]
    have h : q/(1-q) ≤ 1/α := by
      apply (div_le_div_iff₀ d hα).mpr
      linarith only [a]
    have m : (1-q)⁻¹ = 1+q/(1-q) := by field_simp [d.ne']; ring
    unfold u
    rw [m]
    have h' : q/(1-q) ≤ α⁻¹ := by simpa only [one_div] using h
    linarith only [h']
  have D : q/(1-q)^2 ≤ u^2 := by
    calc
      _ = q*((1-q)⁻¹)^2 := by rw [div_eq_mul_inv,inv_pow]
      _ ≤ ((1-q)⁻¹)^2 := mul_le_of_le_one_left (sq_nonneg _) q₁.le
      _ ≤ _ := pow_le_pow_left₀ iP.le v 2
  refine ⟨s₀,o,e₀.trans_le v,?_⟩
  rw [eq]
  linarith only [D,v]

end GLZ.WaveNodes
