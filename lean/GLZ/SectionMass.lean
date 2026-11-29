module

public import GLZ.Diagonal
import Mathlib.Data.Nat.Factorial.Basic

/-! The specialization x=1 has an explicit factorial coefficient in each
retained/deleted column. All identities below keep the normalization of A. -/

@[expose] public section

namespace GLZ.SectionMass

open Polynomial

noncomputable def den (h i : ℕ) : ℝ :=
  3^h * 2^i * (h.factorial : ℝ) * (i.factorial : ℝ)

private noncomputable def fac (n : ℕ) : ℝ := n.factorial

private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1:ℝ)*fac n := by
  simp [fac,Nat.factorial_succ]

private theorem den_retained (h i : ℕ) : den (h+1) i = (3*(h+1:ℝ))*den h i := by
  simp only [den,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add_one]
  ring

private theorem den_deleted (h i : ℕ) : den h (i+1) = (2*(i+1:ℝ))*den h i := by
  simp only [den,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add_one]
  ring

private theorem step_one (p : ℤ[X]) (d : ℕ) : (eulerStep d p).eval 1 = (d:ℤ)*p.eval 1 := by
  simp [eulerStep]

private theorem retain_one {h i : ℕ} {p : ℤ[X]}
    (hp : ((p.eval 1 : ℤ) : ℝ)*den h i = fac (3*h+2*i)) :
    (((retain h i p).eval 1 : ℤ) : ℝ)*den (h+1) i =
      3*(h+1:ℝ)*fac (3*h+2*i+2) := by
  simp only [retain,step_one,Int.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    Nat.cast_mul,Nat.cast_one,den_retained]
  rw [show 3*h+2*i+2 = (3*h+2*i+1)+1 by omega,fac_succ,fac_succ,← hp]
  push_cast
  ring

private theorem delete_one {h i : ℕ} {p : ℤ[X]}
    (hp : ((p.eval 1 : ℤ) : ℝ)*den h i = fac (3*h+2*i)) :
    (((deleteBar h i p).eval 1 : ℤ) : ℝ)*den h (i+1) =
      2*(i+1:ℝ)*fac (3*h+2*i+1) := by
  simp only [deleteBar,step_one,Int.cast_mul,Int.cast_natCast,den_deleted]
  rw [fac_succ,← hp]
  push_cast
  ring

private theorem numerator_mass (h i : ℕ) :
    (((numerator h i).eval 1 : ℤ) : ℝ)*den h i = fac (3*h+2*i) := by
  induction h,i using numerator.induct with
  | case1 => norm_num [numerator,den,fac]
  | case2 h ih =>
    rw [numerator,retain_one ih,show 3*(h+1)+2*0 = (3*h+2*0+2)+1 by omega,fac_succ (3*h+2*0+2)]
    push_cast
    ring
  | case3 i ih =>
    rw [numerator,delete_one ih,show 3*0+2*(i+1) = (3*0+2*i+1)+1 by omega,fac_succ (3*0+2*i+1)]
    push_cast
    ring
  | case4 h i ih₁ ih₂ =>
    rw [numerator,eval_add,Int.cast_add,add_mul,retain_one ih₁,delete_one ih₂,
      show 3*h+2*(i+1)+2 = 3*(h+1)+2*i+1 by omega,
      show 3*(h+1)+2*(i+1) = (3*(h+1)+2*i+1)+1 by omega,fac_succ (3*(h+1)+2*i+1)]
    push_cast
    ring

theorem numerator_at_one (h i : ℕ) :
    (((numerator h i).eval 1 : ℤ) : ℝ) = ((3*h+2*i).factorial : ℝ)/den h i := by
  apply (eq_div_iff ?_).mpr (numerator_mass h i)
  unfold den
  positivity

theorem reduced_at_one {h i : ℕ} (hk : 0 < h+i) :
    (((reduced h i).eval 1 : ℤ) : ℝ) = ((3*h+2*i).factorial : ℝ)/den h i := by
  have H := congrArg (Polynomial.eval (1:ℤ)) (X_mul_reduced h i hk)
  simp only [eval_mul,eval_X,one_mul] at H
  rw [H,numerator_at_one]

/-- Coefficients of Q_N evaluated at x=1, retaining the polynomial spectral variable. -/
noncomputable def sectionOne (N : ℕ) : ℝ[X] :=
  ∑ h ∈ Finset.range (N/2+1), monomial h (((reduced h (N-2*h)).eval 1 : ℤ) : ℝ)

theorem coeff_sectionOne (N h : ℕ) (hh : h ≤ N/2) :
    (sectionOne N).coeff h = (((reduced h (N-2*h)).eval 1 : ℤ) : ℝ) := by
  rw [sectionOne,finsetSum_coeff,Finset.sum_eq_single h,coeff_monomial_same]
  · intro b _ hb
    exact coeff_monomial_of_ne _ hb.symm
  · simp [Finset.mem_range.mpr (show h<N/2+1 by omega)]

theorem sectionOne_coefficient {N h : ℕ} (hN : 0 < N) (hh : h ≤ N/2) :
    (sectionOne N).coeff h = ((2*N-h).factorial : ℝ)/den h (N-2*h) := by
  rw [coeff_sectionOne _ _ hh,reduced_at_one (by omega),
    show 3*h+2*(N-2*h) = 2*N-h by omega]

theorem mass_ratio (F h i : ℕ) :
    4*((i:ℝ)+1)*((i:ℝ)+2)*(((F+1).factorial : ℝ)/den h (i+2)) =
    3*((h:ℝ)+1)*((F:ℝ)+1)*((F.factorial : ℝ)/den (h+1) i) := by
  rw [show i+2 = (i+1)+1 by omega,den_deleted,den_deleted,den_retained,Nat.factorial_succ]
  push_cast
  have hn : 0 < den h i := by unfold den; positivity
  field_simp
  ring

theorem sectionOne_degree_le (N : ℕ) : (sectionOne N).natDegree ≤ N/2 := by
  apply natDegree_sum_le_of_forall_le
  intro h hh
  exact (natDegree_monomial_le ..).trans (by simpa using Finset.mem_range.mp hh)

end GLZ.SectionMass
