module

public import GLZ.DiscretePeak

/-! An explicit order threshold for the dominant-node sign. The resulting
finite-order inequalities use the geometric decay on both sides of the peak. -/

@[expose] public section

namespace GLZ.DiscretePeak

open Filter
open scoped Topology

noncomputable def rho (j : ℕ) : ℝ := base j*((j:ℝ)+1)/j

private theorem rho_pos {j : ℕ} (hj : 0 < j) : 0 < rho j := by
  unfold rho
  exact div_pos (mul_pos (base_mem hj).1 (by positivity)) (by exact_mod_cast hj)

private theorem rho_formula {j : ℕ} (hj : 0 < j) :
    rho j = 1-1/((j:ℝ)*(2*j+1)) := by
  have j' : (0:ℝ) < j := by exact_mod_cast hj
  unfold rho base
  field_simp
  ring

private theorem right_step {j m : ℕ} (hj : 0 < j) (hm : j ≤ m) :
    amp j (m+1) ≤ amp j m*rho j := by
  have j' : (0:ℝ) < j := by exact_mod_cast hj
  have hm' : (j:ℝ) ≤ m := by exact_mod_cast hm
  have h : ((m:ℝ)+1) ≤ m*((j:ℝ)+1)/j := (le_div_iff₀ j').mpr (by nlinarith)
  have H := mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg (base_mem hj).1.le m) (base_mem hj).1.le)
  simp only [amp,Nat.cast_add_one,pow_succ,rho]
  convert H using 1
  ring

private theorem left_step {j m : ℕ} (hj : 0 < j) (hm : m < j) :
    amp j m ≤ amp j (m+1)*rho j := by
  have j' : (0:ℝ) < j := by exact_mod_cast hj
  have m' : (0:ℝ) < m+1 := by positivity
  have hm' : (m:ℝ)+1 ≤ j := by exact_mod_cast hm
  have a : (m:ℝ)/(m+1) ≤ (j-1:ℝ)/j := (div_le_div_iff₀ m' j').mpr (by nlinarith)
  have b : (j-1:ℝ)/j ≤ base j*rho j := by
    have eq : (base j)^2*((j:ℝ)+1)-(j-1) = 2/(2*j+1)^2 := by
      unfold base
      field_simp
      ring
    have hn : (0:ℝ) ≤ 2/(2*j+1)^2 := by positivity
    dsimp only [rho]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right j']
    nlinarith
  have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ m').mp (a.trans b)) (pow_nonneg (base_mem hj).1.le m)
  simp only [amp,Nat.cast_add_one,pow_succ]
  convert H using 1
  ring

private theorem right_decay {j : ℕ} (hj : 0 < j) (s : ℕ) :
    amp j (j+s) ≤ amp j j*(rho j)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,← mul_assoc]
    exact (right_step hj (by omega : j ≤ j+s)).trans (mul_le_mul_of_nonneg_right ih (rho_pos hj).le)

private theorem left_decay {j : ℕ} (hj : 0 < j) (s : ℕ) (hs : s ≤ j) :
    amp j (j-s) ≤ amp j j*(rho j)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have st := left_step hj (by omega : j-(s+1) < j)
    rw [show j-(s+1)+1 = j-s by omega] at st
    rw [pow_succ,← mul_assoc]
    exact st.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (rho_pos hj).le)

private theorem side_bound {j N m s : ℕ} (hj : 0 < j) (ne : m ≠ j) (hm : m ≤ j+s)
    (h : amp j m ≤ amp j j*(rho j)^s) :
    Real.exp m*(ratio j m)^N ≤ Real.exp j*(Real.exp 1*(rho j)^N)^s := by
  have r : ratio j m ≤ (rho j)^s := by
    rw [ratio,ite_eq_right ne]
    exact (div_le_iff₀ (amp_pos hj)).mpr (by simpa [mul_comm] using h)
  have e : Real.exp m ≤ Real.exp j*(Real.exp 1)^s := by
    rw [← Real.exp_nat_mul,mul_one,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact_mod_cast hm
  have b := mul_le_mul e (pow_le_pow_left₀ (ratio_mem hj m).1 r N)
    (pow_nonneg (ratio_mem hj m).1 N) (by positivity)
  simpa only [mul_pow,pow_right_comm (rho j) N s,mul_assoc] using b

/-- The exponent of rho is large enough for both geometric tails. -/
private theorem small_rate {j N : ℕ} (hj : 0 < j) (hN : j*(2*j+1)*(j+2) ≤ N) :
    Real.exp 1*(rho j)^N ≤ Real.exp (-((j:ℝ)+1)) := by
  let D : ℝ := j*(2*(j:ℝ)+1)
  have dp : 0 < D := by dsimp [D]; positivity
  have h : D*((j:ℝ)+2) ≤ N := by dsimp [D]; exact_mod_cast hN
  have R : rho j ≤ Real.exp (-1/D) := by
    rw [rho_formula hj]
    simpa only [D,neg_div,sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-1/D)
  have e := pow_le_pow_left₀ (rho_pos hj).le R N
  rw [← Real.exp_nat_mul] at e
  apply (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have n := (le_div_iff₀ dp).mpr (show ((j:ℝ)+2)*D ≤ N by linarith [mul_comm D ((j:ℝ)+2)])
  rw [← mul_div_assoc,mul_neg,mul_one,neg_div]
  linarith

/-- A concrete sufficient order for the j-th sign probe, uniform in c. -/
theorem negligible_of_cubic {j N : ℕ} (hj : 0 < j) (hN : j*(2*j+1)*(j+2) ≤ N) :
    Summable (fun m : ℕ => Real.exp m * ratio j m^N) ∧
      (∑' m : ℕ, Real.exp m * ratio j m^N) < 1 := by
  let Q := Real.exp 1*(rho j)^N
  let E := Real.exp (j:ℝ)
  let f (m : ℕ) := Real.exp m*ratio j m^N
  let g (m : ℕ) := E*Q^(m+1)
  have qp : 0 < Q := mul_pos (Real.exp_pos _) (pow_pos (rho_pos hj) _)
  have ep : 0 < E := Real.exp_pos _
  have e5 : (5/2:ℝ) ≤ Real.exp 1 := by
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at H ⊢
    exact H
  have e1 : Real.exp 1 ≤ E := Real.exp_le_exp.mpr (by exact_mod_cast hj)
  have err : 2*E+1 < E*Real.exp 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (e5.trans e1)) (sub_nonneg.mpr e5)]
  have bq : Q ≤ (E*Real.exp 1)⁻¹ := by
    simpa only [Q,E,Real.exp_neg,Real.exp_add] using small_rate hj hN
  have tiny : Q*(2*E+1) < 1 := by
    calc _ ≤ (E*Real.exp 1)⁻¹*(2*E+1) := mul_le_mul_of_nonneg_right bq (by positivity)
         _ = (2*E+1)/(E*Real.exp 1) := by ring
         _ < 1 := (div_lt_one (by positivity)).mpr err
  have q1 : Q < 1 := by nlinarith [mul_nonneg qp.le ep.le]
  have geom := hasSum_geometric_of_lt_one qp.le q1
  have gs : HasSum g (E*Q*(1-Q)⁻¹) := by
    simpa only [g,pow_succ,mul_assoc,mul_left_comm,mul_comm] using geom.mul_left (E*Q)
  have gp (m : ℕ) : 0 ≤ g m := mul_nonneg ep.le (pow_nonneg qp.le _)
  have fp (m : ℕ) : 0 ≤ f m := mul_nonneg (Real.exp_pos _).le (pow_nonneg (ratio_mem hj m).1 N)
  have upper (s : ℕ) : f (s+(j+1)) ≤ g s := by
    apply side_bound hj (by omega) (by omega)
    rw [show s+(j+1) = j+(s+1) by omega]
    exact right_decay hj _
  have low (s : ℕ) (hs : s < j) : f (j-1-s) ≤ g s := by
    apply side_bound hj (by omega) (by omega)
    rw [show j-1-s = j-(s+1) by omega]
    exact left_decay hj _ (by omega)
  have tail := gs.summable.of_nonneg_of_le (fun s => fp (s+(j+1))) upper
  have whole := (summable_nat_add_iff (j+1)).mp tail
  have L : (∑ m ∈ Finset.range j, f m) ≤ E*Q*(1-Q)⁻¹ := by
    rw [← Finset.sum_range_reflect f j,← gs.tsum_eq]
    exact (Finset.sum_le_sum (fun m hm => low m (Finset.mem_range.mp hm))).trans
      (gs.summable.sum_le_tsum (Finset.range j) (fun m _ => gp m))
  have R : (∑' s : ℕ, f (s+(j+1))) ≤ E*Q*(1-Q)⁻¹ :=
    (tail.tsum_le_tsum upper gs.summable).trans_eq gs.tsum_eq
  have npos : 0 < N := by
    have : 0 < j*(2*j+1)*(j+2) := by positivity
    omega
  have zj : f j = 0 := by simp [f,ratio,zero_pow npos.ne']
  refine ⟨whole,?_⟩
  change (∑' m, f m) < 1
  rw [← whole.sum_add_tsum_nat_add (j+1),Finset.sum_range_succ,zj,add_zero]
  apply (add_le_add L R).trans_lt
  have t : (2*E*Q)/(1-Q) < 1 := (div_lt_one (sub_pos.mpr q1)).mpr (by linarith [tiny])
  convert t using 1
  ring

end GLZ.DiscretePeak
