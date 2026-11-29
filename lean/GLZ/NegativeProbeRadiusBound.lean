module

public import GLZ.NegativeProbePhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The last integer probe stays a half step from the terminal angle.
This bounds the Gamma rate at all integer probes uniformly in the spectrum. -/

@[expose] public section

namespace GLZ.NegativeClock

open Complex

theorem negativeProbe_norm_le {N j : ℕ} (hN : 400 ≤ N) (hj : cut N < j) (hjN : j ≤ N)
    {a : ℝ} (ha : 1 < a) :
    ‖((-clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I‖ ≤ (201/100)*shape N := by
  let z := ((-clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I
  let m := shape N
  let u := Real.pi/(2*m)
  let θ := z.arg
  have n₀ : (400:ℝ) ≤ N := by exact_mod_cast hN
  have mp : 0 < m := by unfold m shape; linarith only [n₀]
  have mp₀ : (400:ℝ) ≤ m := by unfold m shape; linarith only [n₀]
  have J : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have N' : (j:ℝ) ≤ N := by exact_mod_cast hjN
  have H : m*θ = (j:ℝ)*Real.pi := phase_probe_integer hj hjN ha
  have u₀ : 0 < u := div_pos Real.pi_pos (by positivity)
  have u₁ : u ≤ 1/10 := by
    unfold u
    apply (div_le_iff₀ (by positivity : 0 < 2*m)).mpr
    linarith only [mp₀,Real.pi_lt_four]
  have E : m*u = Real.pi/2 := by unfold u; field_simp [mp.ne'] <;> ring
  have left : u ≤ θ := by
    apply le_of_mul_le_mul_left _ mp
    rw [E,H]
    linarith only [mul_le_mul_of_nonneg_right J Real.pi_pos.le,Real.pi_pos]
  have right : u ≤ Real.pi-θ := by
    apply le_of_mul_le_mul_left _ mp
    rw [E,mul_sub,H]
    have Z : (1/2:ℝ) ≤ m-j := by unfold m shape; linarith only [N']
    nlinarith only [mul_le_mul_of_nonneg_right Z Real.pi_pos.le]
  have sin0 : Real.sin u ≤ Real.sin θ := by
    have e : -(Real.pi/2) ≤ u := by linarith only [Real.pi_pos,u₀]
    rcases le_total θ (Real.pi/2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two e h left
    · rw [← Real.sin_pi_sub θ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two e (by linarith only [h]) right
  have eps : (200/201)*u ≤ Real.sin u := by
    have h := pow_le_pow_left₀ u₀.le u₁ 2
    have e : u^2 ≤ (1/100:ℝ) := h.trans_eq (by norm_num)
    nlinarith only [Real.sin_ge_sub_cube u₀.le,mul_le_mul_of_nonneg_left e u₀.le,u₀]
  have zi : z.im = Real.pi := by simp [z,mul_im]
  have K := mul_le_mul_of_nonneg_left (eps.trans sin0) (norm_nonneg z)
  rw [norm_mul_sin_arg z,zi] at K
  have Q : ((201/100)*m)*((200/201)*u) = Real.pi := by
    calc
      _ = 2*(m*u) := by ring
      _ = _ := by rw [E]; ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (200/201)*u)
  rw [Q]
  exact K

end GLZ.NegativeClock
