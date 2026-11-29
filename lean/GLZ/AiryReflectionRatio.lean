module

public import GLZ.AiryProbeBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Absorb the normalization at the turning point into the geometric
decay of the independently tilted reflected branch. -/

@[expose] public section

namespace GLZ.PositivePhase

private theorem succ_le_two_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n h =>
    rw [pow_succ]
    have p : 1 ≤ (2:ℕ)^n := Nat.one_le_pow n 2 (by decide)
    omega

theorem airy_reflection_ratio_small {W K γ : ℝ} {N : ℕ}
    (hN : 400 ≤ N) (hW : 0 < W) (hK : Real.sqrt 2 ≤ K)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hc : γ^3 = W/((N:ℝ)+1))
    (hr : Real.sqrt 2*W/K ≤ 3/10) :
    (21:ℝ)*((Real.sqrt 2*W/K)^(N+1))/(Real.pi*γ) ≤ 1/1000 := by
  let m := (N:ℝ)+1
  let r := Real.sqrt 2*W/K
  have kp : 0 < K := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).trans_le hK
  have rp : 0 ≤ r := by unfold r; positivity
  have M : m ≤ (2:ℝ)^N := by unfold m; exact_mod_cast succ_le_two_pow N
  have B : Real.sqrt 2/K ≤ 1 := (div_le_one kp).mpr hK
  have G : W/γ ≤ m := by
    apply (div_le_iff₀ hγ).mpr
    have p : γ^3 ≤ γ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hγ.le hγ₁ (by decide : (1:ℕ) ≤ 3)
    have w : W = γ^3*m := by unfold m; rw [hc]; field_simp
    rw [w,mul_comm m]
    exact mul_le_mul_of_nonneg_right p (by unfold m; positivity)
  have E : r^(N+1)/γ ≤ (3/5)^N := by
    calc
      _ = (Real.sqrt 2/K)*(W/γ)*r^N := by unfold r; rw [pow_succ]; ring
      _ ≤ 1*m*(3/10)^N :=
        mul_le_mul (mul_le_mul B G (by positivity) zero_le_one)
          (pow_le_pow_left₀ rp hr N) (pow_nonneg rp _) (by unfold m; positivity)
      _ ≤ _ := by
        rw [one_mul,show (3/5:ℝ) = 2*(3/10) by norm_num,mul_pow]
        exact mul_le_mul_of_nonneg_right M (by positivity)
  have H : (3/5:ℝ)^N ≤ (3/5:ℝ)^20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ = (21/Real.pi)*(r^(N+1)/γ) := by unfold r; ring
    _ ≤ 7*(3/5:ℝ)^20 := by
      apply mul_le_mul _ (E.trans H) (by positivity) (by norm_num)
      apply (div_le_iff₀ Real.pi_pos).mpr
      linarith only [Real.pi_gt_three]
    _ ≤ _ := by norm_num

end GLZ.PositivePhase
