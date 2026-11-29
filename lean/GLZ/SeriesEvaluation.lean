module

public import GLZ.Mobius
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Passage from the exact formal identity to an ordinary convergent real
series. Multiplication by X and by 1-X is proved directly on partial sums. -/

@[expose] public section

namespace GLZ

open PowerSeries
open scoped Topology

def SumsAt (F : PowerSeries ℝ) (x v : ℝ) : Prop :=
  HasSum (fun m => coeff m F*x^m) v

private theorem sums_X {F : PowerSeries ℝ} {x v : ℝ} (h : SumsAt F x v) :
    SumsAt (X*F) x (x*v) := by
  unfold SumsAt
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,coeff_zero_X_mul,zero_mul,sub_zero,coeff_succ_X_mul,pow_succ]
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h.mul_left x

private theorem sums_den {F : PowerSeries ℝ} {x v : ℝ} (h : SumsAt F x v) (d : ℕ) :
    SumsAt ((1-X)^d * F) x ((1-x)^d*v) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have H := ih.sub (sums_X ih)
    simpa only [SumsAt,pow_succ',mul_assoc,sub_mul,one_mul,map_sub,Pi.sub_apply] using H

private theorem sums_poly (p : Polynomial ℝ) (x : ℝ) : SumsAt (p : PowerSeries ℝ) x (p.eval x) := by
  unfold SumsAt
  rw [Polynomial.eval_eq_sum_range]
  simp only [Polynomial.coeff_coe]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have h := Nat.not_lt.mp (fun ht => hn (Finset.mem_range.mpr ht)); omega),zero_mul]

theorem SumsAt.neg {F : PowerSeries ℝ} {x v : ℝ} (h : SumsAt F x v) : SumsAt (-F) x (-v) := by
  unfold SumsAt at h ⊢
  simpa only [map_neg, neg_mul] using h.neg

private theorem sums_add {F G : PowerSeries ℝ} {x u v : ℝ} (hf : SumsAt F x u)
    (hg : SumsAt G x v) : SumsAt (F+G) x (u+v) := by
  unfold SumsAt at *
  simpa only [map_add, add_mul] using hf.add hg

private theorem sums_mul {F G : PowerSeries ℝ} {x u v : ℝ} (hf : SumsAt F x u)
    (hg : SumsAt G x v) : SumsAt (F*G) x (u*v) := by
  unfold SumsAt at *
  rw [← hf.tsum_eq, ← hg.tsum_eq]
  apply (hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm).congr_fun
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show x^n = x^i*x^(n-i) by rw [← pow_add, Nat.add_sub_of_le (by
    have h := Finset.mem_range.mp hi
    omega)]]
  ring

theorem SumsAt.aeval {F : PowerSeries ℝ} {x v : ℝ} (h : SumsAt F x v) (p : Polynomial ℝ) :
    SumsAt (Polynomial.aeval F p) x (p.eval v) := by
  have powers (n : ℕ) : SumsAt (F^n) x (v^n) := by
    induction n with
    | zero => simpa using sums_poly (1 : Polynomial ℝ) x
    | succ n ih => simpa only [pow_succ] using sums_mul ih h
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Polynomial.eval_add] using sums_add hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact sums_mul (by simpa using sums_poly (Polynomial.C a) x) (powers n)

/-- The geometric power series in the inverted spectral coordinate. -/
theorem sums_inverted_geom {x : ℝ} (hx : |x| < 1) :
    SumsAt inverseGeom x (-(x*(1-x)⁻¹)) := by
  have h : SumsAt geom x (1-x)⁻¹ := by
    unfold SumsAt geom
    simpa only [coeff_mk, Pi.one_apply, one_mul] using
      (hasSum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs] : ‖x‖ < 1))
  exact (sums_X h).neg

theorem pencil_evaluation_from_nodes {N : ℕ} (hN : 0 < N) {c x v : ℝ}
    (h : HasSum (fun m => coeff m (diagonalSeries N c)*x^m) v) :
    (1-x)^(2*N+1)*v = x*(pencil N c).eval x := by
  have L := sums_den h (2*N+1)
  rw [pencil_generating_function _ hN] at L
  exact HasSum.unique L (sums_X (sums_poly (pencil N c) x))

end GLZ
