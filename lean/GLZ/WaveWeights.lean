module

public import GLZ.WaveNodes

/-! Evaluation of the individual Lagrange residues. The same positive
amplitudes occur on the two branches, with reciprocal velocity ratio. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset NodeBounds

noncomputable def own (j k : ℕ) : ℝ :=
  if k=j then 1 else (1-((k:ℝ)+1)/(j+1))⁻¹

noncomputable def other (b : ℝ) (j k : ℕ) : ℝ :=
  (1+((k:ℝ)+1)/(b*(j+1)))⁻¹

/-- Here j=0 is the first physical node, with velocity proportional to 1. -/
noncomputable def weight (b : ℝ) (j m : ℕ) :=
  (∏ k ∈ range m,own j k)*(∏ k ∈ range m,other b j k)

private theorem residue_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
    residue univ v i = ∏ j, if j=i then 1 else (1-v j/v i)⁻¹ := by
  classical
  rw [← univ.mul_prod_erase (fun j => if j=i then (1:ℝ) else (1-v j/v i)⁻¹) (mem_univ i)]
  simp only [↓reduceIte,one_mul,residue]
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]

private theorem ownFactor {m : ℕ} (i j : Fin m) {p : ℝ} (hp : p ≠ 0) :
    (if i=j then 1 else (1-(p*((i.val:ℝ)+1))/(p*((j.val:ℝ)+1)))⁻¹) = own j.val i.val := by
  by_cases he : i=j
  · simp [he,own]
  have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
  simp [he,own,hn,mul_div_mul_left _ _ hp]

private theorem otherFactor {m : ℕ} (i j : Fin m) {p q b : ℝ} (hp : p ≠ 0) (hb : b ≠ 0)
    (hq : q*b = -p) :
    (1-q*((i.val:ℝ)+1)/(p*((j.val:ℝ)+1)))⁻¹ = other b j.val i.val := by
  unfold other
  congr 1
  have jp : (j.val:ℝ)+1 ≠ 0 := by positivity
  field_simp [hp,hb,jp]
  linear_combination -((i.val:ℝ)+1)*hq

theorem fast_residue {a : ℝ} (ha : 1 < a) {m : ℕ} (j : Fin m) :
    residue univ (rate a) (Sum.inl j) = weight a j.val m := by
  have d : a-1 ≠ 0 := (sub_pos.mpr ha).ne'
  have an : a ≠ 0 := by linarith
  have pn : a/(a-1) ≠ 0 := div_ne_zero an d
  rw [residue_univ,Fintype.prod_sum_type]
  simp only [Sum.inl.injEq,Sum.inr_ne_inl,↓reduceIte,rate,Sum.elim_inl,Sum.elim_inr]
  simp_rw [ownFactor _ _ pn,otherFactor (p := a/(a-1)) (b := a) _ _ pn an
    (show -(1/(a-1))*a = -(a/(a-1)) by ring)]
  rw [Fin.prod_univ_eq_prod_range (own j.val),Fin.prod_univ_eq_prod_range (other a j.val)]
  rfl

theorem slow_residue {a : ℝ} (ha : 1 < a) {m : ℕ} (j : Fin m) :
    residue univ (rate a) (Sum.inr j) = weight a⁻¹ j.val m := by
  have d : a-1 ≠ 0 := (sub_pos.mpr ha).ne'
  have an : a ≠ 0 := by linarith
  have pn : -(1/(a-1)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero d)
  rw [residue_univ,Fintype.prod_sum_type]
  simp only [Sum.inr.injEq,Sum.inl_ne_inr,↓reduceIte,rate,Sum.elim_inl,Sum.elim_inr]
  simp_rw [ownFactor _ _ pn,otherFactor (p := -(1/(a-1))) (b := a⁻¹) _ _ pn (inv_ne_zero an)
    (show a/(a-1)*a⁻¹ = -(-(1/(a-1))) by field_simp)]
  rw [Fin.prod_univ_eq_prod_range (own j.val),Fin.prod_univ_eq_prod_range (other a⁻¹ j.val)]
  exact mul_comm ..

/-- The real GLZ node, expressed as the two finite sums at the fast and slow
velocities. The formula also retains their difference in odd orders. -/
theorem node_two_waves {a : ℝ} (ha : 1 < a) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    value (a/(a-1)^2) n m =
      (∑ j ∈ range m, weight a j m * (a/(a-1)*((j:ℝ)+1))^n) +
      (∑ j ∈ range m, weight a⁻¹ j m * (-(1/(a-1))*((j:ℝ)+1))^n) := by
  rw [node_residues ha hm,Fintype.sum_sum_type]
  simp only [fast_residue ha,slow_residue ha]
  simp only [rate,Sum.elim_inl,Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => weight a j m*(a/(a-1)*(j+1))^n),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => weight a⁻¹ j m*(-(1/(a-1))*(j+1))^n)]

/-- The positive lowest-order amplitude at physical node j+1. -/
noncomputable def beta (b : ℝ) (j : ℕ) : ℝ :=
  (((j:ℝ)+1)^j/(j.factorial:ℝ))*(∏ k ∈ range (j+1),other b j k)

noncomputable def gamma (b : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => gamma b j k*(b*((j:ℝ)+1)^2/(((k:ℝ)+1)*((b+1)*(j+1)+k+1)))

private theorem own_prefix (j : ℕ) :
    (∏ k ∈ range j, own j k) = ((j:ℝ)+1)^j/(j.factorial:ℝ) := by
  have each (k : ℕ) (hk : k < j) : own j k = ((j:ℝ)+1)/(j-k : ℕ) := by
    rw [own,ite_eq_right (Nat.ne_of_lt hk),Nat.cast_sub hk.le]
    have h : 0 < (j:ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
    rw [show 1-((k:ℝ)+1)/(j+1) = ((j:ℝ)-k)/(j+1) by field_simp; ring, inv_div]
  rw [prod_congr rfl (fun k hk => each k (mem_range.mp hk)),Finset.prod_div_distrib,Finset.prod_const,
    card_range]
  congr 1
  norm_cast
  have rev := Finset.prod_range_reflect (fun k : ℕ => k+1) j
  calc (∏ k ∈ range j,(j-k)) = ∏ k ∈ range j, ((j-1-k)+1) := by
         apply prod_congr rfl
         intro k hk
         have := mem_range.mp hk
         omega
       _ = ∏ k ∈ range j,(k+1) := rev
       _ = j.factorial := by simp

theorem at_central (b : ℝ) (j : ℕ) : weight b j (j+1) = beta b j := by
  rw [weight,prod_range_succ,show own j j = 1 by simp [own],mul_one,own_prefix,beta]

theorem weight_at_offset {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    weight b j (j+1+k) = (-1:ℝ)^k*beta b j*gamma b j k := by
  induction k with
  | zero => simp [at_central,gamma]
  | succ k ih =>
    let l := j+1+k
    have ne : l ≠ j := by dsimp [l]; omega
    have eq : own j l * other b j l = -(b*((j:ℝ)+1)^2/(((k:ℝ)+1)*((b+1)*(j+1)+k+1))) := by
      have J : 0 < (j:ℝ)+1 := by positivity
      have K : 0 < (k:ℝ)+1 := by positivity
      rw [own,ite_eq_right ne,other]
      simp only [l,Nat.cast_add,Nat.cast_one]
      rw [show 1-((j:ℝ)+1+k+1)/(j+1) = -(((k:ℝ)+1)/(j+1)) by field_simp; ring,
        inv_neg,inv_div,show 1+((j:ℝ)+1+k+1)/(b*(j+1)) =
          ((b+1)*(j+1)+k+1)/(b*(j+1)) by field_simp; ring,inv_div]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    have step : weight b j (l+1) = weight b j l*(own j l*other b j l) := by
      simp only [weight,prod_range_succ]
      ring
    rw [show j+1+(k+1) = l+1 by omega,step,eq,show weight b j l = _ from ih,pow_succ,gamma]
    ring

end GLZ.WaveNodes
