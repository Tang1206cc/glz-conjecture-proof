module

public import GLZ.AiryPhaseGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform parameter bounds at the four Airy probes. The estimates
use the largest of the four rational coordinates. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set GLZ.AirySeries

theorem coordinate_le_last_value (i : Fin 4) : coordinate i ≤ 1843/250 := by
  have h : coordinateQ i ≤ (1843/250:ℚ) := by fin_cases i <;> decide +kernel
  simpa only [coordinate,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

noncomputable def airyScale (W m : ℝ) : ℝ := (W/m)^(1/3:ℝ)

theorem airyScale_cube {W m : ℝ} (hW : 0 < W) (hm : 0 < m) :
    (airyScale W m)^3 = W/m := by
  unfold airyScale
  rw [← Real.rpow_mul_natCast (div_nonneg hW.le hm.le)]
  norm_num

set_option maxHeartbeats 800000 in
theorem airyProbeParameters {W m μ ν β : ℝ} (hm : 401 ≤ m) (hW : 0 < W)
    (hW₂ : W ≤ 2) (hWτ : W ≤ 614/1000+2*(1-ν))
    (hμ : 0 < μ) (hμ₄ : μ ≤ 1843/250)
    (hν : ν < 1) (hc : Real.cos β = ν)
    (hβ : β ∈ Icc (0:ℝ) (Real.pi/2))
    (h : (2*(1-ν))^3*m^2 = μ^3*W^2) :
    let γ := airyScale W m
    1887/2000 < ν ∧ W ≤ 727/1000 ∧ 0 < γ ∧ γ ≤ 61/500 ∧ β < 17/50 ∧
      Real.sqrt μ ≤ β/γ ∧ β/γ ≤ (201/200)*Real.sqrt μ ∧
      Real.sqrt 2*W/(W+Real.pi*ν) ≤ 3/10 := by
  let τ := 2*(1-ν)
  let γ := airyScale W m
  have tp : 0 < τ := mul_pos (by norm_num) (sub_pos.mpr hν)
  have mp : 0 < m := by linarith
  have gp : 0 < γ := Real.rpow_pos_of_pos (div_pos hW mp) _
  have gc : γ^3 = W/m := airyScale_cube hW mp
  have M : μ^3 ≤ (1843/250:ℝ)^3 := pow_le_pow_left₀ hμ.le hμ₄ 3
  have refine_bound {p q : ℝ} (p₀ : 0 ≤ p) (wq : W ≤ q)
      (b : (1843/250:ℝ)^3*q^2 < p^3*401^2) : τ < p := by
    by_contra! H
    have L := mul_le_mul (pow_le_pow_left₀ p₀ H 3)
      (pow_le_pow_left₀ (by norm_num) hm 2) (by norm_num) (pow_nonneg tp.le 3)
    have U := mul_le_mul M (pow_le_pow_left₀ hW.le wq 2)
      (sq_nonneg W) (by positivity : 0 ≤ (1843/250:ℝ)^3)
    change τ^3*m^2 = μ^3*W^2 at h
    exact (not_lt_of_ge (L.trans (h.le.trans U))) b
  have wτ : W ≤ 614/1000+τ := hWτ
  have t₁ : τ < 220/1000 := refine_bound (by norm_num) hW₂ (by norm_num)
  have t₂ : τ < 123/1000 := refine_bound (by norm_num) (show W ≤ 834/1000 by linarith) (by norm_num)
  have t₃ : τ < 113/1000 := refine_bound (by norm_num) (show W ≤ 737/1000 by linarith) (by norm_num)
  have WU : W ≤ 727/1000 := by linarith only [wτ,t₃]
  have νL : (1887/2000:ℝ) < ν := by unfold τ at t₃; linarith only [t₃]
  have gU : γ ≤ 61/500 := by
    have e : W/m ≤ (61/500:ℝ)^3 := by
      apply (div_le_iff₀ mp).mpr
      linarith only [WU,show (61/500:ℝ)^3*401 ≤ (61/500:ℝ)^3*m by gcongr]
    by_contra! N
    exact (not_lt_of_ge (gc ▸ e)) (pow_lt_pow_left₀ N (by norm_num) (by decide : (3:ℕ) ≠ 0))
  have E : τ^3 = (μ*γ^2)^3 := by
    calc
      _ = μ^3*(W/m)^2 := by
        rw [div_pow,← mul_div_assoc]
        apply (eq_div_iff (pow_ne_zero _ mp.ne')).mpr
        exact h
      _ = _ := by rw [← gc]; ring
  have tμ : τ = μ*γ^2 := (pow_left_inj₀ tp.le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp E
  have sτ : τ = (2*Real.sin (β/2))^2 := by
    have c : Real.cos β = 1-2*Real.sin (β/2)^2 :=
      (congrArg Real.cos (show β = 2*(β/2) by ring)).trans (Real.cos_two_mul_eq_one_sub _)
    unfold τ
    rw [← hc,c]
    ring
  have βp : 0 < β := by
    by_contra! e
    have z : β = 0 := by linarith only [hβ.1,e]
    rw [z,Real.cos_zero] at hc
    linarith only [hc,hν]
  have b34 : β < 17/50 := by
    by_contra! bh
    have Q := Real.monotoneOn_sin
      (show (17/100:ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_gt_three])
      (show β/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [hβ.2,Real.pi_pos])
      (show (17/100:ℝ) ≤ β/2 by linarith)
    have L := Real.sin_gt_sub_cube (show (0:ℝ) < 17/100 by norm_num)
    have R : (169/1000:ℝ) ≤ Real.sin (β/2) := by linarith only [Q,L]
    have N := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*(169/1000) by norm_num)
      (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ) ≤ 2)) 2
    rw [← sτ] at N
    norm_num at N
    linarith only [t₃,N]
  have sqτ : Real.sqrt τ = Real.sqrt μ*γ := by
    rw [tμ,Real.sqrt_mul hμ.le,Real.sqrt_sq gp.le]
  have lb : Real.sqrt μ ≤ β/γ := by
    apply (le_div_iff₀ gp).mpr
    rw [← sqτ,Real.sqrt_le_left hβ.1]
    unfold τ
    linarith only [Real.one_sub_sq_div_two_le_cos (x := β),hc]
  have ub : β/γ ≤ (201/200)*Real.sqrt μ := by
    let d : ℝ := 1-(17/50:ℝ)^2/24
    have dp : 0 < d := by norm_num [d]
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < β/2 by positivity)
      (by linarith only [hβ.2,Real.pi_pos] : β/2 < Real.pi)
    have E₁ : Real.sqrt τ = 2*Real.sin (β/2) := by rw [sτ,Real.sqrt_sq (by positivity)]
    have B : d*β ≤ Real.sqrt τ := by
      rw [E₁]
      have I := pow_le_pow_left₀ hβ.1 b34.le 2
      have Q : d ≤ 1-β^2/24 := by unfold d; linarith only [I]
      have H := Real.sin_gt_sub_cube (show 0 < β/2 by positivity)
      nlinarith only [H,mul_le_mul_of_nonneg_right Q hβ.1]
    have U : β ≤ (201/200)*Real.sqrt τ := calc
      β ≤ Real.sqrt τ/d := (le_div_iff₀ dp).mpr (by simpa only [mul_comm] using B)
      _ ≤ _ := by
        rw [div_eq_mul_inv,mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        rw [inv_eq_one_div]
        apply (div_le_iff₀ dp).mpr
        norm_num [d]
    apply (div_le_iff₀ gp).mpr
    rw [sqτ] at U
    simpa only [mul_assoc] using U
  have qr : Real.sqrt 2*W/(W+Real.pi*ν) ≤ 3/10 := by
    have vp : 0 < ν := by linarith only [νL]
    apply (div_le_iff₀ (add_pos hW (mul_pos Real.pi_pos vp))).mpr
    have t : Real.sqrt 2 ≤ 1415/1000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have a := mul_le_mul_of_nonneg_right t hW.le
    have b := mul_le_mul_of_nonneg_right Real.pi_gt_three.le vp.le
    linarith only [a,b,WU,νL]
  exact ⟨νL,WU,gp,gU,b34,lb,ub,qr⟩

end GLZ.PositivePhase
