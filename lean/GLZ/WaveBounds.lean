module

public import GLZ.WaveWeights
public import Mathlib.Analysis.Complex.Exponential

/-! Positive amplitudes and the relative bounds which survive odd-order
cancellation as the two spectral speeds approach equal magnitudes. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset

private noncomputable def damping (b J K : ℝ) := (b*J)/(b*J+K)

private theorem damp_pos {b J K : ℝ} (hb : 0 < b) (hJ : 0 < J) (hK : 0 ≤ K) :
    0 < damping b J K := div_pos (mul_pos hb hJ) (add_pos_of_pos_of_nonneg (mul_pos hb hJ) hK)

private theorem damp_le_one {b J K : ℝ} (hb : 0 < b) (hJ : 0 < J) (hK : 0 ≤ K) :
    damping b J K ≤ 1 := by
  apply (div_le_one (add_pos_of_pos_of_nonneg (mul_pos hb hJ) hK)).mpr
  linarith

private theorem damp_ratio {b a J K : ℝ} (hb : 0 < b) (h : b ≤ a) (hJ : 0 < J) (hK : 0 ≤ K) :
    (b/a)*damping a J K ≤ damping b J K ∧ damping b J K ≤ damping a J K := by
  have ha := hb.trans_le h
  have d1 := add_pos_of_pos_of_nonneg (mul_pos hb hJ) hK
  have d2 := add_pos_of_pos_of_nonneg (mul_pos ha hJ) hK
  unfold damping
  rw [show b/a*(a*J/(a*J+K)) = b*J/(a*J+K) by field_simp]
  constructor
  · exact div_le_div_of_nonneg_left (mul_pos hb hJ).le d1 (by linarith [mul_le_mul_of_nonneg_right h hJ.le])
  · rw [div_le_div_iff₀ d1 d2]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hJ.le) hK]

private theorem other_damp {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    other b j k = damping b (j+1) (k+1) := by
  have e : 1+((k:ℝ)+1)/(b*(j+1)) = (b*(j+1)+(k+1))/(b*(j+1)) := by field_simp
  rw [other,e,inv_div,damping]

theorem beta_pos {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < beta b j := by
  apply mul_pos (by positivity)
  exact prod_pos fun k _ => (other_damp hb j k).symm ▸ damp_pos hb (by positivity) (by positivity)

theorem beta_le_exp {b : ℝ} (hb : 0 < b) (j : ℕ) : beta b j ≤ Real.exp (j+1) := by
  apply le_trans (mul_le_of_le_one_right (by positivity) (prod_le_one₀ ?_ ?_))
    (Real.pow_div_factorial_le_exp ((j:ℝ)+1) (by positivity) j)
  · intro k _
    rw [other_damp hb]
    exact (damp_pos hb (by positivity) (by positivity)).le
  · intro k _
    rw [other_damp hb]
    exact damp_le_one hb (by positivity) (by positivity)

private theorem gamma_step {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    gamma b j (k+1) = gamma b j k * (((j:ℝ)+1)/(k+1)) * damping b (j+1) ((j+1)+k+1) := by
  rw [gamma,damping]
  have t : (b+1)*((j:ℝ)+1)+k+1 = b*(j+1)+((j+1)+k+1) := by ring
  rw [t]
  field_simp

theorem gamma_pos {b : ℝ} (hb : 0 < b) (j k : ℕ) : 0 < gamma b j k := by
  induction k with
  | zero => simp [gamma]
  | succ k ih =>
    rw [gamma_step hb]
    exact mul_pos (mul_pos ih (by positivity)) (damp_pos hb (by positivity) (by positivity))

theorem gamma_le_exp_term {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    gamma b j k ≤ ((j:ℝ)+1)^k/(k.factorial:ℝ) := by
  induction k with
  | zero => simp [gamma]
  | succ k ih =>
    rw [gamma_step hb]
    apply le_trans (mul_le_of_le_one_right (mul_nonneg (gamma_pos hb _ _).le (by positivity))
      (damp_le_one hb (by positivity) (by positivity)))
    calc _ ≤ (((j:ℝ)+1)^k/(k.factorial:ℝ))*((j+1)/(k+1)) := mul_le_mul_of_nonneg_right ih (by positivity)
         _ = _ := by rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

private theorem beta_compare {b a : ℝ} (hb : 0 < b) (h : b ≤ a) (j : ℕ) :
    (b/a)^(j+1)*beta a j ≤ beta b j ∧ beta b j ≤ beta a j := by
  have ha := hb.trans_le h
  let t := b/a
  let S := range (j+1)
  have rel (k : ℕ) : t*other a j k ≤ other b j k ∧ other b j k ≤ other a j k := by
    rw [other_damp ha,other_damp hb]
    exact damp_ratio hb h (by positivity) (by positivity)
  have op (u : ℝ) (hu : 0 < u) (k : ℕ) : 0 ≤ other u j k := by
    rw [other_damp hu]; exact (damp_pos hu (by positivity) (by positivity)).le
  have lo := prod_le_prod₀ (s := S) (fun k _ => mul_nonneg (div_pos hb ha).le (op a ha k)) (fun k _ => (rel k).1)
  have hi := prod_le_prod₀ (s := S) (fun k _ => op b hb k) (fun k _ => (rel k).2)
  simp only [prod_mul_distrib,prod_const,S,card_range] at lo hi
  unfold beta
  rw [mul_left_comm]
  exact ⟨mul_le_mul_of_nonneg_left lo (by positivity),mul_le_mul_of_nonneg_left hi (by positivity)⟩

private theorem gamma_compare {b a : ℝ} (hb : 0 < b) (h : b ≤ a) (j k : ℕ) :
    (b/a)^k*gamma a j k ≤ gamma b j k ∧ gamma b j k ≤ gamma a j k := by
  have ha := hb.trans_le h
  induction k with
  | zero => simp [gamma]
  | succ k ih =>
    let J : ℝ := (j:ℝ)+1
    let K : ℝ := (k:ℝ)+1
    have jp : 0 < J := by dsimp [J]; positivity
    have kp : 0 < K := by dsimp [K]; positivity
    let x : ℝ := J+k+1
    have xp : 0 ≤ x := by dsimp [x]; positivity
    have d := damp_ratio hb h jp xp
    rw [gamma_step hb,gamma_step ha,pow_succ]
    change ((b/a)^k*(b/a))*(gamma a j k*(J/K)*damping a J x) ≤ gamma b j k*(J/K)*damping b J x ∧
      gamma b j k*(J/K)*damping b J x ≤ gamma a j k*(J/K)*damping a J x
    have f := mul_le_mul_of_nonneg_right ih.1 (div_pos jp kp).le
    have l := mul_le_mul f d.1 (mul_nonneg (div_pos hb ha).le (damp_pos ha jp xp).le)
      (mul_nonneg (gamma_pos hb _ _).le (div_pos jp kp).le)
    refine ⟨?_,mul_le_mul (mul_le_mul_of_nonneg_right ih.2 (div_pos jp kp).le) d.2
      (damp_pos hb jp xp).le (mul_nonneg (gamma_pos ha _ _).le (div_pos jp kp).le)⟩
    convert l using 1
    ring

/-- Uniform control of each slow unsigned contribution relative to the fast
one. The two endpoints retain the factor required at odd order. -/
theorem paired_amplitude {a : ℝ} (ha : 1 < a) (j k n : ℕ) :
    (a⁻¹)^n*(a⁻¹/a)^(j+1+k)*(beta a j*gamma a j k) ≤
      (a⁻¹)^n*(beta a⁻¹ j*gamma a⁻¹ j k) ∧
    (a⁻¹)^n*(beta a⁻¹ j*gamma a⁻¹ j k) ≤ (a⁻¹)^n*(beta a j*gamma a j k) := by
  have ap : 0 < a := by linarith
  have ai := inv_pos.mpr ap
  have cmp : a⁻¹ ≤ a := (inv_lt_one_of_one_lt₀ ha).le.trans ha.le
  have B := beta_compare ai cmp j
  have G := gamma_compare ai cmp j k
  have l := mul_le_mul B.1 G.1 (mul_nonneg (pow_nonneg (div_pos ai ap).le _) (gamma_pos ap ..).le) (beta_pos ai j).le
  have h := mul_le_mul B.2 G.2 (gamma_pos ai j k).le (beta_pos ap j).le
  refine ⟨?_,mul_le_mul_of_nonneg_left h (pow_pos ai _).le⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos ai _).le
  rw [pow_add]
  convert l using 1
  ring

end GLZ.WaveNodes
