module

public import GLZ.NodeBounds
public import Mathlib.LinearAlgebra.Lagrange

/-! Exact two-velocity partial fractions of the original GLZ nodes.
All identities are finite before continuation or interchange of any real series. -/

@[expose] public section

namespace GLZ.WaveNodes

open PowerSeries NodeBounds
open scoped PowerSeries Polynomial

noncomputable def column (c : ℝ) (m : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n => value c n m

noncomputable def quadratic (c t : ℝ) : ℝ⟦X⟧ :=
  1-C t*X-C (c*t^2)*X^2

theorem column_step (c : ℝ) (m : ℕ) :
    quadratic c (m+1) * column c (m+1) = column c m := by
  rw [quadratic,sub_mul,sub_mul,one_mul,mul_assoc,mul_assoc]
  ext n
  cases n with
  | zero => simp [column,value_zero]
  | succ n =>
    cases n with
    | zero =>
      simp only [map_sub,coeff_C_mul,coeff_succ_X_mul,column,coeff_mk,value_zero,
        pow_two,mul_assoc,coeff_zero_X_mul,mul_zero,sub_zero,mul_one]
      linarith [value_one_succ c m]
    | succ n =>
      simp only [map_sub,coeff_C_mul,pow_two,mul_assoc,coeff_succ_X_mul,column,coeff_mk]
      linarith [value_succ c n m]

theorem column_product (c : ℝ) (m : ℕ) :
    (∏ j ∈ Finset.range m, quadratic c (j+1)) * column c m = 1 := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,one_mul]
    ext n
    cases n <;> simp [column,value_zero,value_at_zero,coeff_one]
  | succ m ih => rw [Finset.prod_range_succ,mul_assoc,column_step,ih]

noncomputable def linear (y : ℝ) : ℝ⟦X⟧ := 1-C y*X

noncomputable def geometric (y : ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n => y^n

theorem linear_geometric (y : ℝ) : linear y * geometric y = 1 := by
  rw [linear,sub_mul,one_mul,mul_assoc]
  ext n
  cases n <;> simp [geometric,coeff_succ_X_mul,coeff_one,pow_succ']

noncomputable def residue {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) (i : ι) :=
  ∏ j ∈ S.erase i, (1-v j/v i)⁻¹

private theorem basisDivisor_eq {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hne : p ≠ q) :
    Lagrange.basisDivisor p⁻¹ q⁻¹ =
    Polynomial.C ((1-q/p)⁻¹)*(1-Polynomial.C q*Polynomial.X) := by
  apply Polynomial.funext
  intro x
  simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_X]
  have eq : 1-q/p = (p-q)/p := by field_simp
  rw [eq]
  field_simp [hp,hq,sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm]
  ring

/-- Resolving a finite product at distinct, nonzero velocities is a Lagrange
partition of unity at the reciprocal velocities. -/
theorem partial_fractions {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ)
    (hS : S.Nonempty) (hv : Set.InjOn v S) (nz : ∀ i ∈ S, v i ≠ 0)
    (p : ℝ⟦X⟧) (hp : (∏ i ∈ S, linear (v i))*p = 1) :
    p = ∑ i ∈ S, C (residue S v i)*geometric (v i) := by
  classical
  have invinj : Set.InjOn (fun i => (v i)⁻¹) S :=
    fun _ hi _ hj he => hv hi hj (inv_injective he)
  have part := Lagrange.sum_basis invinj hS
  let mapP : ℝ[X] →+* ℝ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom (R := ℝ)
  have factor (i) (hi : i ∈ S) : mapP (Lagrange.basis S (fun i => (v i)⁻¹) i) =
      C (residue S v i)*(∏ j ∈ S.erase i, linear (v j)) := by
    rw [Lagrange.basis,map_prod]
    simp only [residue,map_prod]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    rw [basisDivisor_eq (nz i hi) (nz j mem) (fun he => ne (hv hi mem he).symm)]
    simp [mapP,linear]
  have total : (∑ i ∈ S, C (residue S v i)*(∏ j ∈ S.erase i,linear (v j))) = 1 := by
    have he := congrArg mapP part
    rw [map_sum,map_one] at he
    exact (Finset.sum_congr rfl factor).symm.trans he
  calc p = (∑ i ∈ S,C (residue S v i)*(∏ j ∈ S.erase i,linear (v j)))*p := by rw [total,one_mul]
       _ = _ := by
         rw [Finset.sum_mul]
         apply Finset.sum_congr rfl
         intro i hi
         rw [mul_assoc]
         apply congrArg (C (residue S v i)*·)
         have H : linear (v i)*((∏ j ∈ S.erase i,linear (v j)) *p)=1 := by
           rw [← mul_assoc,S.mul_prod_erase (fun j => linear (v j)) hi,hp]
         calc _ = (linear (v i)*geometric (v i))*((∏ j ∈ S.erase i,linear (v j))*p) := by
                  rw [linear_geometric,one_mul]
              _ = geometric (v i)*(linear (v i)*((∏ j ∈ S.erase i,linear (v j))*p)) := by ring
              _ = _ := by rw [H,mul_one]

/-- The speeds are written without a square root by using c=a/(a-1)². -/
noncomputable def rate (a : ℝ) {m : ℕ} : Fin m ⊕ Fin m → ℝ :=
  Sum.elim (fun j => a/(a-1)*(j.val+1)) (fun j => -(1/(a-1))*(j.val+1))

private theorem rate_properties {a : ℝ} (ha : 1 < a) (m : ℕ) :
    Function.Injective (@rate a m) ∧ ∀ i, @rate a m i ≠ 0 := by
  have p : 0 < a/(a-1) := div_pos (by linarith) (by linarith)
  have q : 0 < 1/(a-1) := one_div_pos.mpr (by linarith)
  have J (i : Fin m) : 0 < (i.val:ℝ)+1 := by positivity
  constructor
  · intro i j eq
    cases i <;> cases j <;> simp only [rate,Sum.elim_inl,Sum.elim_inr] at eq
    · congr 1; apply Fin.ext; exact_mod_cast add_right_cancel (mul_left_cancel₀ p.ne' eq)
    · rename_i u w
      linarith [mul_pos p (J u),mul_pos q (J w)]
    · rename_i u w
      linarith [mul_pos p (J w),mul_pos q (J u)]
    · congr 1; apply Fin.ext; exact_mod_cast add_right_cancel (mul_left_cancel₀ (neg_ne_zero.mpr q.ne') eq)
  · rintro (i|i)
    · exact (mul_pos p (J i)).ne'
    · exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr q) (J i)).ne

private theorem linear_pair {a : ℝ} (ha : 1 < a) (j : ℝ) :
    linear (a/(a-1)*j)*linear (-(1/(a-1))*j) = quadratic (a/(a-1)^2) j := by
  have ne : a-1 ≠ 0 := (sub_pos.mpr ha).ne'
  have add : a/(a-1)*j + (-(1/(a-1))*j) = j := by field_simp; ring
  have mul : (a/(a-1)*j)*(-(1/(a-1))*j) = -(a/(a-1)^2*j^2) := by field_simp
  unfold linear quadratic
  have e1 := congrArg (C : ℝ →+* ℝ⟦X⟧) add
  have e2 := congrArg (C : ℝ →+* ℝ⟦X⟧) mul
  rw [map_add] at e1
  rw [map_mul,map_neg] at e2
  linear_combination -(X:ℝ⟦X⟧)*e1+X^2*e2

theorem node_residues {a : ℝ} (ha : 1 < a) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    value (a/(a-1)^2) n m =
      ∑ i : Fin m ⊕ Fin m, residue Finset.univ (rate a) i*(rate a i)^n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨inj,nz⟩ := rate_properties ha m
  have prod : (∏ i : Fin m ⊕ Fin m,linear (rate a i))*column (a/(a-1)^2) m = 1 := by
    rw [Fintype.prod_sum_type,← Finset.prod_mul_distrib]
    simp only [rate,Sum.elim_inl,Sum.elim_inr,linear_pair ha]
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => quadratic (a/(a-1)^2) (j+1)) m]
    exact column_product _ _
  have h := partial_fractions Finset.univ (rate a) Finset.univ_nonempty inj.injOn (fun i _ => nz i) _ prod
  have e := congrArg (coeff n) h
  simpa only [column,geometric,coeff_mk,map_sum,coeff_C_mul] using e

end GLZ.WaveNodes
