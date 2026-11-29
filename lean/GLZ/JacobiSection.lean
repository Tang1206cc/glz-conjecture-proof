module

public import GLZ.JacobiRoots
public import GLZ.SectionMass
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Order.Interval.Set.Monotone

/-! The factorial section at x=1 is, after reversal and scaling, a shifted
Jacobi polynomial. Its negative roots are all distinct for every order. -/

@[expose] public section

namespace GLZ.SectionMass

open Polynomial

private theorem adjacent {N d e j : ℕ} (par : N = 2*d+e) (he : e ≤ 1) (hj : j < d) :
    8*((j:ℝ)+1)*(2*(e:ℝ)+1+2*j)*(sectionOne N).coeff (d-(j+1)) =
    3*((d:ℝ)-j)*(2*(N:ℝ)-d+1+j)*(sectionOne N).coeff (d-j) := by
  let h := d-(j+1)
  let i := 2*j+e
  let F := 2*N-(d-j)
  have hN : 0 < N := by omega
  have hd : N/2 = d := by omega
  have h₁ : d-(j+1) = h := rfl
  have h₂ : d-j = h+1 := by dsimp [h]; omega
  rw [sectionOne_coefficient hN (by omega),sectionOne_coefficient hN (by omega)]
  rw [h₁,h₂,show 2*N-h = F+1 by dsimp [h,F]; omega,
    show 2*N-(h+1) = F by dsimp [h,F]; omega,
    show N-2*h = i+2 by dsimp [h,i]; omega,show N-2*(h+1) = i by dsimp [h,i]; omega]
  have hi : ((i:ℝ)+1)*((i:ℝ)+2) = 2*((j:ℝ)+1)*(2*(e:ℝ)+1+2*j) := by
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;> dsimp [i] <;> push_cast <;> ring
  have hf : (F:ℝ) = 2*N-d+j := by
    dsimp [F]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring
  have hh : (h:ℝ)+1 = d-j := by
    dsimp [h]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have H := mass_ratio F h i
  rw [show (4:ℝ)*(i+1)*(i+2) = 4*(((i:ℝ)+1)*(i+2)) by ring,hi,hh,hf] at H
  linear_combination H

noncomputable def jacobi (N d : ℕ) : ℝ[X] :=
  ((sectionOne N).reflect d).comp (C (-16/3:ℝ)*X)

private theorem jacobi_coeff {N d j : ℕ} (hj : j ≤ d) :
    (jacobi N d).coeff j = (sectionOne N).coeff (d-j)*(-16/3:ℝ)^j := by
  simp [jacobi,revAt_le hj]

private theorem jacobi_coeff_above {N d j : ℕ} (hd : N/2 ≤ d) (hj : d < j) :
    (jacobi N d).coeff j = 0 := by
  simp [jacobi,revAt_eq_self_of_lt hj,
    coeff_eq_zero_of_natDegree_lt ((sectionOne_degree_le N).trans_lt (hd.trans_lt hj))]

private theorem jacobi_ratio {N d e : ℕ} (par : N = 2*d+e) (he : e ≤ 1) (j : ℕ) :
    ((j:ℝ)+1)*(j+e+1/2:ℝ)*(jacobi N d).coeff (j+1) =
    -((d:ℝ)-j)*(2*N-d+1+j)*(jacobi N d).coeff j := by
  rcases lt_trichotomy j d with hj | rfl | hj
  · rw [jacobi_coeff (by omega),jacobi_coeff hj.le,pow_succ]
    linear_combination -((-16/3:ℝ)^j)/3 * adjacent par he hj
  · rw [jacobi_coeff_above (by omega) (by omega),sub_self]
    ring
  · rw [jacobi_coeff_above (by omega) (by omega),jacobi_coeff_above (by omega) hj]
    ring

private noncomputable def euler (p : ℝ[X]) := X*p.derivative

private theorem euler_coeff (p : ℝ[X]) (j : ℕ) : (euler p).coeff j = (j:ℝ)*p.coeff j := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

private theorem step_coeff (a b : ℝ) (p : ℝ[X]) (j : ℕ) :
    (JacobiRoots.step a b p.derivative).coeff j =
    ((j:ℝ)+1)*(j+a)*p.coeff (j+1) - j*(j-1+a+b)*p.coeff j := by
  have eq : JacobiRoots.step a b p.derivative =
      euler p.derivative+C a*p.derivative - (euler (euler p)+C (a+b-1)*euler p) := by
    simp [JacobiRoots.step,euler,derivative_mul]
    ring
  rw [eq]
  simp only [coeff_sub,coeff_add,coeff_C_mul,euler_coeff,coeff_derivative]
  ring

theorem jacobi_equation {N d e : ℕ} (par : N = 2*d+e) (he : e ≤ 1) :
    JacobiRoots.step ((e:ℝ)+1/2) ((N:ℝ)+3/2) (jacobi N d).derivative =
    -C ((d:ℝ)*(d-1+((e:ℝ)+1/2)+((N:ℝ)+3/2)))*jacobi N d := by
  ext j
  rw [step_coeff,neg_mul,coeff_neg,coeff_C_mul]
  have R := jacobi_ratio par he j
  have hN : (N:ℝ) = 2*d+e := by exact_mod_cast par
  rw [hN] at R ⊢
  linear_combination R

theorem jacobi_interior (N : ℕ) : JacobiRoots.Interior (jacobi N (N/2)) (N/2) :=
  JacobiRoots.interior_of_equation _ (by positivity : 0 < ((N%2:ℕ):ℝ)+1/2)
    (by positivity) _ (jacobi_equation (by omega : N = 2*(N/2)+N%2) (by omega))

theorem sectionOne_negative_roots (N : ℕ) :
    ∃ r : Fin (N/2) → ℝ, StrictMono r ∧
      ∀ i, r i < 0 ∧ (sectionOne N).eval (r i) = 0 := by
  obtain ⟨t,ht,hs⟩ := jacobi_interior N
  let r (i : Fin (N/2)) := ((-16/3:ℝ)*t i.val)⁻¹
  have pos (i : Fin (N/2)) : 0 < t i.val := (ht i.val i.isLt).1.1
  have neg (i : Fin (N/2)) : (-16/3:ℝ)*t i.val < 0 := mul_neg_of_neg_of_pos (by norm_num) (pos i)
  have ts : StrictMonoOn t (Set.Iic (N/2-1)) :=
    strictMonoOn_Iic_of_lt_succ fun j hj => hs j (by omega)
  refine ⟨r,?_,?_⟩
  · intro i j hij
    have lt : t i.val < t j.val := ts (show i.val ≤ N/2-1 by have := i.isLt; omega)
      (show j.val ≤ N/2-1 by have := j.isLt; omega) hij
    simpa only [r,one_div] using one_div_lt_one_div_of_neg_of_lt (neg i)
      (mul_lt_mul_of_neg_left lt (by norm_num : (-16/3:ℝ)<0))
  · intro i
    have nr : r i < 0 := inv_lt_zero'.mpr (neg i)
    let _ : Invertible (r i) := invertibleOfNonzero nr.ne
    have ht' := (ht i.val i.isLt).2
    rw [jacobi,eval_comp,eval_mul,eval_C,eval_X] at ht'
    refine ⟨nr,?_⟩
    have hh := eval₂_reflect_eq_zero_iff (RingHom.id ℝ) (r i) (N/2) (sectionOne N) (sectionOne_degree_le _)
    simpa only [eval₂_id] using hh.mp (by simpa [r,invOf_eq_inv] using ht')

end GLZ.SectionMass
