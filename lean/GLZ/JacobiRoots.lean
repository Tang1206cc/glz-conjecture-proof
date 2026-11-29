module

public import GLZ.Certificates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! A Jacobi differential equation forces the full number of distinct roots in
(0,1). Weighted Rolle iteration avoids any library assumption about special
function zeros. The GLZ section at x=1 has the half-integer Jacobi parameters. -/

@[expose] public section

namespace GLZ.JacobiRoots

open Polynomial Set

noncomputable def step (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X*(1-X)*p.derivative + (C a*(1-X)-C b*X)*p

def Interior (p : ℝ[X]) (n : ℕ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ j < n, r j ∈ Ioo 0 1 ∧ p.eval (r j) = 0) ∧
    ∀ j, j+1 < n → r j < r (j+1)

private theorem weight_deriv (a b : ℝ) (p : ℝ[X]) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t : ℝ => t^a * (1-t)^b * p.eval t)
      (x^(a-1)*(1-x)^(b-1)*(step a b p).eval x) x := by
  have hx' := sub_pos.mpr hx.2
  have h₁ := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')
  have h₂ := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx'.ne')).comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  convert (h₁.mul h₂).mul (p.hasDerivAt x) using 1
  · rfl
  · simp only [step,eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,zero_sub,Function.comp_apply,Pi.mul_apply]
    rw [Real.rpow_sub_one hx.1.ne',Real.rpow_sub_one hx'.ne']
    field_simp [hx.1.ne',hx'.ne']
    ring

/-- Endpoints contribute the two additional zeros of the weighted function.
Rolle's theorem then gives one zero in each successive open interval. -/
theorem step_interior {p : ℝ[X]} {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : Interior p n) : Interior (step a b p) (n+1) := by
  obtain ⟨r,hr,hinc⟩ := hp
  let edge (j : ℕ) : ℝ := if j=0 then 0 else if j≤n then r (j-1) else 1
  have zero : edge 0 = 0 := by simp [edge]
  have last : edge (n+1) = 1 := by simp [edge]
  have mid (i : ℕ) (hi : i < n) : edge (i+1) = r i := by simp [edge,show i+1 ≤ n by omega]
  have inside (j : ℕ) : 0 ≤ edge j ∧ edge j ≤ 1 := by
    cases j with
    | zero => simp [zero]
    | succ i =>
      by_cases hi : i < n
      · rw [mid i hi]; exact ⟨(hr i hi).1.1.le,(hr i hi).1.2.le⟩
      · simp [edge,show ¬i+1≤n by omega]
  have inc (j : ℕ) (hj : j ≤ n) : edge j < edge (j+1) := by
    cases j with
    | zero =>
      rw [zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [last]
      · rw [mid 0 hn]; exact (hr 0 hn).1.1
    | succ i =>
      rw [mid i (by omega)]
      rcases lt_or_eq_of_le hj with hi | he
      · rw [mid (i+1) hi]; exact hinc i hi
      · rw [he,last]; exact (hr i (by omega)).1.2
  let f (t : ℝ) := t^a*(1-t)^b*p.eval t
  have fc : Continuous f := by dsimp [f]; fun_prop (disch := positivity)
  have fzero (j : ℕ) : f (edge j) = 0 := by
    cases j with
    | zero => simp [f,zero,Real.zero_rpow ha.ne']
    | succ j =>
      by_cases hj : j < n
      · simp [f,mid j hj,(hr j hj).2]
      · simp [f,edge,show ¬j+1≤n by omega, Real.zero_rpow hb.ne']
  have point (j : ℕ) : ∃ t : ℝ, j ≤ n → t ∈ Ioo (edge j) (edge (j+1)) ∧
      (step a b p).eval t = 0 := by
    by_cases hj : j ≤ n
    · have hder (x : ℝ) (hx : x ∈ Ioo (edge j) (edge (j+1))) :
          HasDerivAt f (x^(a-1)*(1-x)^(b-1)*(step a b p).eval x) x :=
        weight_deriv _ _ _ ⟨(inside j).1.trans_lt hx.1,hx.2.trans_le (inside _).2⟩
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f _ (inc j hj) fc.continuousOn hder
      rw [fzero,fzero,sub_self,zero_div] at he
      have t₀ := (inside j).1.trans_lt ht.1
      have t₁ := ht.2.trans_le (inside (j+1)).2
      have w := mul_pos (Real.rpow_pos_of_pos t₀ (a-1)) (Real.rpow_pos_of_pos (sub_pos.mpr t₁) (b-1))
      exact ⟨t,fun _ => ⟨ht,(mul_eq_zero.mp he).resolve_left w.ne'⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose t ht using point
  exact ⟨t,fun j hj => ⟨⟨(inside j).1.trans_lt (ht j (by omega)).1.1,
    (ht j (by omega)).1.2.trans_le (inside _).2⟩,(ht j (by omega)).2⟩,
    fun j hj => (ht j (by omega)).1.2.trans (ht (j+1) (by omega)).1.1⟩

private theorem derivative_step (a b : ℝ) (p : ℝ[X]) :
    (step a b p).derivative = step (a+1) (b+1) p.derivative - C (a+b)*p := by
  simp [step,Polynomial.derivative_mul]
  ring

/-- Shifted Jacobi equation with positive endpoint weights. -/
theorem interior_of_equation (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ[X])
    (h : step a b p.derivative = -C ((n:ℝ)*((n:ℝ)-1+a+b))*p) : Interior p n := by
  induction n generalizing a b p with
  | zero => exact ⟨fun _ => 0,by omega,by omega⟩
  | succ n ih =>
    have eq := congrArg Polynomial.derivative h
    rw [derivative_step,neg_mul,Polynomial.derivative_neg,Polynomial.derivative_C_mul] at eq
    have hs : step (a+1) (b+1) p.derivative.derivative =
        -C ((n:ℝ)*((n:ℝ)-1+(a+1)+(b+1)))*p.derivative := by
      have hnum : (((n+1 : ℕ):ℝ)*(((n+1 : ℕ):ℝ)-1+a+b)) =
          ((n:ℝ)*((n:ℝ)-1+(a+1)+(b+1)))+(a+b) := by push_cast; ring
      rw [hnum] at eq
      simp only [map_add] at eq ⊢
      linear_combination eq
    have hd := ih (by positivity : 0 < a+1) (by positivity : 0 < b+1) p.derivative hs
    obtain ⟨r,hr,inc⟩ := step_interior ha hb hd
    refine ⟨r,?_,inc⟩
    intro j hj
    obtain ⟨where',zero⟩ := hr j hj
    rw [h,eval_mul,eval_neg,eval_C] at zero
    have hl : 0 < ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)-1+a+b) := by push_cast; simp; positivity
    exact ⟨where',(mul_eq_zero.mp zero).resolve_left (neg_ne_zero.mpr hl.ne')⟩

end GLZ.JacobiRoots
