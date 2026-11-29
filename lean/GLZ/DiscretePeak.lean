module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic

/-! For each positive integer j, the sequence m b^m has a strict, unique
maximum at j for an explicit rational b. High powers dominate the entire
exponentially weighted tail, independently of any spectral parameter. -/

@[expose] public section

namespace GLZ.DiscretePeak

open Filter
open scoped Topology

noncomputable def base (j : ℕ) : ℝ := (2*(j:ℝ)-1)/(2*j+1)

theorem base_mem {j : ℕ} (hj : 0 < j) : 0 < base j ∧ base j < 1 := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold base
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith

theorem base_lt {i j : ℕ} (hij : i < j) : base i < base j := by
  unfold base
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : (i:ℝ) < j := by exact_mod_cast hij
  nlinarith

noncomputable def amp (j m : ℕ) : ℝ := m*(base j)^m

theorem amp_nonneg {j : ℕ} (hj : 0 < j) (m : ℕ) : 0 ≤ amp j m :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (base_mem hj).1.le _)

theorem amp_pos {j : ℕ} (hj : 0 < j) : 0 < amp j j :=
  mul_pos (by exact_mod_cast hj) (pow_pos (base_mem hj).1 _)

theorem peak {j m : ℕ} (hj : 0 < j) (hm : m ≠ j) : amp j m < amp j j := by
  have factor (a : ℕ) : amp j (a+1)-amp j a =
      (base j)^a * ((2*(j:ℝ)-2*a-1)/(2*j+1)) := by
    simp only [amp,Nat.cast_add_one,pow_succ]
    conv_lhs => enter [1,2,2]; unfold base
    field_simp
    ring
  have up (a : ℕ) (ha : a < j) : amp j a < amp j (a+1) := by
    have one : (a:ℝ)+1 ≤ j := by exact_mod_cast ha
    apply sub_pos.mp
    rw [factor]
    exact mul_pos (pow_pos (base_mem hj).1 _) (div_pos (by linarith) (by positivity))
  have down (a : ℕ) (ha : j ≤ a) : amp j (a+1) < amp j a := by
    have e : (j:ℝ) ≤ a := by exact_mod_cast ha
    apply sub_neg.mp
    rw [factor]
    exact mul_neg_of_pos_of_neg (pow_pos (base_mem hj).1 _) (div_neg_of_neg_of_pos (by linarith) (by positivity))
  rcases lt_or_gt_of_ne hm with h | h
  · exact (strictMonoOn_Iic_of_lt_succ up) h.le (show j ≤ j by omega) h
  · obtain ⟨a,ha⟩ : ∃ a, m = (j+a)+1 := ⟨m-j-1,by omega⟩
    rw [ha]
    clear ha hm h
    induction a with
    | zero => simpa using down j le_rfl
    | succ a ih => exact (down (j+a+1) (by omega)).trans ih

noncomputable def ratio (j m : ℕ) : ℝ := if m=j then 0 else amp j m / amp j j

theorem ratio_mem {j : ℕ} (hj : 0 < j) (m : ℕ) : 0 ≤ ratio j m ∧ ratio j m < 1 := by
  by_cases h : m=j
  · simp [ratio,h]
  · simp only [ratio,h,↓reduceIte]
    exact ⟨div_nonneg (amp_nonneg hj _) (amp_pos hj).le,(div_lt_one (amp_pos hj)).mpr (peak hj h)⟩

private theorem summable_majorant {j n : ℕ} (hj : 0 < j) (hn : Real.exp 1*base j^n < 1) :
    Summable fun m : ℕ => Real.exp m * (amp j m / amp j j)^n := by
  have x : ‖Real.exp 1*base j^n‖ < 1 := by
    rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (base_mem hj).1.le _))]
  have s := (summable_pow_mul_geometric_of_norm_lt_one n x).mul_right (1/(amp j j)^n)
  refine s.congr fun m => ?_
  have e : Real.exp (m:ℝ) = (Real.exp 1)^m := by simp
  simp only [e,amp,div_pow,mul_pow,pow_right_comm (base j) n m]
  ring

/-- The unsigned mass away from j goes to zero after normalizing at its peak. -/
theorem negligible {j : ℕ} (hj : 0 < j) :
    ∀ᶠ n : ℕ in atTop, Summable (fun m : ℕ => Real.exp m * ratio j m^n) ∧
      (∑' m : ℕ, Real.exp m * ratio j m^n) < 1 := by
  let f (n m : ℕ) := Real.exp m * ratio j m^n
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (base_mem hj).1.le (base_mem hj).2
  have lim : Tendsto (fun n : ℕ => Real.exp 1*base j^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul (Real.exp 1)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lim.eventually (eventually_lt_nhds zero_lt_one))
  let bound (m : ℕ) := Real.exp m*(amp j m/amp j j)^L
  have sb : Summable bound := summable_majorant hj (hL L le_rfl)
  have bdd : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ‖f n m‖ ≤ bound m := by
    filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0] with n hn hn' m
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f n m from
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (ratio_mem hj m).1 _))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases h : m=j
    · simp only [ratio,h,↓reduceIte,zero_pow hn'.ne']
      exact pow_nonneg (div_nonneg (amp_nonneg hj _) (amp_pos hj).le) _
    · simpa only [ratio,h,↓reduceIte] using
        pow_le_pow_of_le_one (ratio_mem hj m).1 (ratio_mem hj m).2.le hn
  have vanish (m : ℕ) : Tendsto (fun n => f n m) atTop (𝓝 0) := by
    simpa only [f,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_mem hj m).1 (ratio_mem hj m).2).const_mul (Real.exp m)
  have total : Tendsto (fun n => ∑' m, f n m) atTop (𝓝 0) := by
    simpa only [tsum_zero,Pi.tsum_apply] using tendsto_tsum_of_dominated_convergence sb vanish bdd
  filter_upwards [bdd,total.eventually (eventually_lt_nhds zero_lt_one)] with n hb ht
  exact ⟨sb.of_norm_bounded hb,ht⟩

end GLZ.DiscretePeak
