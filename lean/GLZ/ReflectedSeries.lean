module

public import GLZ.SeriesEvaluation

/-! The expansion of the spectral pencil in the inverse variable. Its
coefficients are finite products, even though the original series used
reciprocal factors. This works on both parts of the real axis with |x|>1. -/

@[expose] public section

namespace GLZ

open Finset
open scoped Polynomial PowerSeries

/-- The node with index `-m-1` is the coefficient of this polynomial. -/
noncomputable def reflectedFactor (c t : ℝ) : ℝ[X] :=
  1 + Polynomial.C t*Polynomial.X - Polynomial.C (c*t^2)*Polynomial.X^2

noncomputable def reflectedNode (c : ℝ) (m : ℕ) : ℝ[X] :=
  ∏ j ∈ range m, reflectedFactor c ((j:ℝ)+1)

private theorem reflectedNode_step (c : ℝ) (m : ℕ) :
    reflectedNode c (m+1) = reflectedNode c m +
      Polynomial.C ((m:ℝ)+1)*(Polynomial.X*reflectedNode c m) -
      Polynomial.C (c*((m:ℝ)+1)^2)*(Polynomial.X*(Polynomial.X*reflectedNode c m)) := by
  rw [reflectedNode, prod_range_succ, ← reflectedNode, reflectedFactor]
  ring

noncomputable def reflectedSeries (c : ℝ) (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (reflectedNode c m).coeff n

private theorem reflectedSeries_zero (c : ℝ) : reflectedSeries c 0 = geom := by
  ext n
  simp [reflectedSeries, geom, reflectedNode, reflectedFactor, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod]

private theorem reflectedSeries_one (c : ℝ) :
    (1-PowerSeries.X)*reflectedSeries c 1 = eulerSeries (PowerSeries.X*reflectedSeries c 0) := by
  ext m
  cases m with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      euler_coeff, Nat.cast_zero, zero_mul, reflectedSeries, PowerSeries.coeff_mk,
      reflectedNode, range_zero, prod_empty, Polynomial.coeff_one]
    norm_num
  | succ m =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, euler_coeff,
      reflectedSeries, PowerSeries.coeff_mk, reflectedNode_step, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, Nat.cast_add_one]
    ring

private theorem reflectedSeries_next (c : ℝ) (n : ℕ) :
    (1-PowerSeries.X)*reflectedSeries c (n+2) =
      eulerSeries (PowerSeries.X*reflectedSeries c (n+1)) -
      PowerSeries.C c*eulerSeries (eulerSeries (PowerSeries.X*reflectedSeries c n)) := by
  ext m
  cases m with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      euler_coeff, Nat.cast_zero, PowerSeries.coeff_C_mul, mul_zero,
      reflectedSeries, PowerSeries.coeff_mk, reflectedNode, range_zero, prod_empty,
      Polynomial.coeff_one]
    simp
  | succ m =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, euler_coeff,
      PowerSeries.coeff_C_mul, reflectedSeries, PowerSeries.coeff_mk, reflectedNode_step,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Nat.cast_add_one]
    ring

private noncomputable def invertedCorrection (c : ℝ) : ℕ → PowerSeries ℝ
  | 0 => 0
  | j+1 => PowerSeries.C c * eulerSeries (PowerSeries.X*reflectedSeries c j)

private theorem euler_neg (F : PowerSeries ℝ) : eulerSeries (-F) = -eulerSeries F := by
  simp only [eulerSeries,map_neg,mul_neg]

private theorem euler_add (F G : PowerSeries ℝ) :
    eulerSeries (F+G) = eulerSeries F+eulerSeries G := by
  simp only [eulerSeries,map_add,mul_add]

private theorem euler_const_mul (c : ℝ) (F : PowerSeries ℝ) :
    eulerSeries (PowerSeries.C c*F) = PowerSeries.C c*eulerSeries F := by
  simp [eulerSeries, Derivation.leibniz, smul_eq_mul, mul_left_comm]

private theorem reflected_pair (c : ℝ) (n : ℕ) :
    Polynomial.aeval inverseGeom (mobiusPair c n).1 = -(PowerSeries.X*reflectedSeries c n) ∧
    Polynomial.aeval inverseGeom (mobiusPair c n).2 =
      -(PowerSeries.X*reflectedSeries c n) + invertedCorrection c n := by
  induction n with
  | zero => simp [mobiusPair, inverseGeom, reflectedSeries_zero, invertedCorrection]
  | succ n ih =>
    have step : Polynomial.aeval inverseGeom (Polynomial.X*mobiusEuler (mobiusPair c n).2) =
        -(PowerSeries.X*reflectedSeries c (n+1)) := by
      rw [map_mul, Polynomial.aeval_X, inverseGeom_euler, ih.2]
      have e : -eulerSeries (-(PowerSeries.X*reflectedSeries c n) + invertedCorrection c n) =
          (1-PowerSeries.X)*reflectedSeries c (n+1) := by
        cases n with
        | zero =>
          simpa only [invertedCorrection, add_zero, euler_neg, neg_neg] using (reflectedSeries_one c).symm
        | succ n =>
          rw [invertedCorrection, euler_add, euler_neg, euler_const_mul, reflectedSeries_next]
          ring
      rw [e, ← mul_assoc, inverseGeom_mul_den, neg_mul]
    refine ⟨step, ?_⟩
    change Polynomial.aeval inverseGeom (Polynomial.X*mobiusEuler (mobiusPair c n).2 +
      Polynomial.C c * mobiusEuler (mobiusPair c n).1) = _
    rw [map_add, step, map_mul, Polynomial.aeval_C, inverseGeom_euler, ih.1]
    rw [euler_neg,neg_neg,invertedCorrection]
    rfl

theorem mobiusPair_inverse_series (c : ℝ) (n : ℕ) :
    Polynomial.aeval inverseGeom (mobiusPair c n).1 = -(PowerSeries.X*reflectedSeries c n) :=
  (reflected_pair c n).1

/-- An absolutely convergent expansion of the pencil at the real inverse
coordinate. The factor on the right restores its exact sign. -/
theorem pencil_hasSum_reflected {n : ℕ} (hn : 0 < n) (c : ℝ) {y : ℝ} (hy : y ≠ 0)
    (hy' : |y| < 1) :
    HasSum (fun m => (reflectedNode c m).coeff n * y^m)
      ((pencil n c).eval y⁻¹ / (y^2 * (y⁻¹-1)^(2*n+1))) := by
  let s := -(y*(1-y)⁻¹)
  let p := (mobiusPair c n).1
  let v := p.eval s / (-y)
  have S : SumsAt (-(PowerSeries.X*reflectedSeries c n)) y (p.eval s) :=
    (mobiusPair_inverse_series c n) ▸ (sums_inverted_geom hy').aeval p
  unfold SumsAt at S
  rw [← hasSum_nat_add_iff' 1] at S
  simp only [sum_range_one, map_neg, PowerSeries.coeff_zero_X_mul, neg_zero, zero_mul, sub_zero,
    PowerSeries.coeff_succ_X_mul, pow_succ, reflectedSeries, PowerSeries.coeff_mk] at S
  have H : HasSum (fun m => (reflectedNode c m).coeff n * y^m) v := by
    have sum := (S.mul_left ((-y)⁻¹)).congr_fun (g := fun m : ℕ => (reflectedNode c m).coeff n * y^m)
      (fun m => by field_simp)
    simpa only [v, div_eq_mul_inv, mul_comm] using sum
  have hn1 : 1-y ≠ 0 := by
    have := (abs_lt.mp hy').2
    linarith
  have hs : (1-y⁻¹)*s = 1 := by
    dsimp only [s]
    field_simp
    ring
  have eq := mobiusPair_eval hn c y⁻¹ s hs
  change y⁻¹*(pencil n c).eval y⁻¹ = (1-y⁻¹)^(2*n+1)*p.eval s at eq
  have hf : p.eval s = (-y)*v := by
    dsimp only [v]
    field_simp
  have hneg : (1-y⁻¹)^(2*n+1) = -(y⁻¹-1)^(2*n+1) := by
    have odd : Odd (2*n+1) := ⟨n,rfl⟩
    rw [show 1-y⁻¹ = -(y⁻¹-1) by ring, odd.neg_pow]
  have E : (pencil n c).eval y⁻¹ = (y^2 * (y⁻¹-1)^(2*n+1))*v := by
    rw [hf, hneg] at eq
    calc
      _ = y*(y⁻¹*(pencil n c).eval y⁻¹) := by rw [← mul_assoc, mul_inv_cancel₀ hy, one_mul]
      _ = _ := by rw [eq]; ring
  rw [E, mul_div_cancel_left₀ v]
  · exact H
  · refine mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ ?_)
    intro h
    rw [sub_eq_zero.mp h, sub_self, zero_mul] at hs
    norm_num at hs

end GLZ
