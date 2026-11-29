module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv

/-! Termwise differentiation and real coefficients of the normalized
hypergeometric series used in the Bessel connection formula. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric
open scoped Nat

local notation "Q" => Complex.regularizedHGFun
local notation "C" => Complex.regularizedHGFunCoeff

private theorem besselCoeff_shift (b : ℂ) (n : ℕ) :
    (n+1:ℂ)*C 0 {b} (n+1) = C 0 {b+1} n := by
  simp only [regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,Multiset.map_singleton,
    Multiset.prod_singleton,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show b+((n:ℂ)+1) = b+1+(n:ℂ) by ring,mul_assoc,one_div,mul_inv_rev,
    mul_left_comm ((n:ℂ)+1),mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),mul_one,one_div]

theorem besselSeries_eq_tsum (b z : ℂ) :
    Q 0 {b} z = ∑' n : ℕ, z^n*C 0 {b} n := by
  unfold regularizedHGFun
  rw [regularizedHGFunSeries,← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul,mul_comm]

theorem besselSeries_deriv (b z : ℂ) :
    HasDerivAt (Q 0 {b}) (Q 0 {b+1} z) z := by
  let F (n : ℕ) (w : ℂ) := w^n*C 0 {b} n
  let R : ℝ := ‖z‖+1
  let U := ball (0:ℂ) R
  have R₀ : 0 ≤ R := by unfold R; positivity
  have zU : z ∈ U := by simp [U,R,dist_zero_right]
  let B (n : ℕ) := R^n*‖C 0 {b} n‖
  have hB : Summable B := by
    have e := (summable_pow_mul_regularizedHGFunCoeff_zero (b := {b}) (R:ℂ)).norm
    simpa only [B,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg R₀] using e
  have diff (n : ℕ) : DifferentiableOn ℂ (F n) U := by unfold F; fun_prop
  have bound (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖F n w‖ ≤ B n := by
    have e : ‖w‖ ≤ R := (by simpa only [U,mem_ball,dist_zero_right] using hw : ‖w‖ < R).le
    unfold F B
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e _) (norm_nonneg _)
  have h := Complex.hasSum_deriv_of_summable_norm hB diff isOpen_ball bound zU
  have s : (fun w => ∑' n, F n w) = Q 0 {b} := funext fun w => (besselSeries_eq_tsum b w).symm
  rw [s] at h
  have e₀ : deriv (F 0) z = 0 := by simp [F]
  have e₁ (n : ℕ) : deriv (F (n+1)) z = z^n*C 0 {b+1} n := by
    have D := (((hasDerivAt_id z).pow (n+1)).mul_const (C 0 {b} (n+1))).deriv
    change deriv (F (n+1)) z = _ at D
    rw [D]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,id_eq,mul_one]
    calc
      ((n:ℂ)+1)*z^n*C 0 {b} (n+1) = z^n*(((n:ℂ)+1)*C 0 {b} (n+1)) := by ring
      _ = _ := by rw [besselCoeff_shift]
  have e := h.tsum_eq
  rw [h.summable.tsum_eq_zero_add,e₀,zero_add] at e
  simp_rw [e₁] at e
  rw [← besselSeries_eq_tsum] at e
  rw [e]
  exact (analyticAt_regularizedHGFun_zero z).differentiableAt.hasDerivAt

noncomputable def realBesselSeries (b x : ℝ) : ℝ := (Q 0 {(b:ℂ)} (x:ℂ)).re

theorem realBesselSeries_deriv (b x : ℝ) :
    HasDerivAt (realBesselSeries b) (realBesselSeries (b+1) x) x := by
  have h := (besselSeries_deriv (b:ℂ) (x:ℂ)).real_of_complex
  change HasDerivAt (realBesselSeries b) ((Q 0 {(b:ℂ)+1} (x:ℂ)).re) x at h
  rw [show (b:ℂ)+1 = ((b+1:ℝ):ℂ) by simp] at h
  exact h

theorem realBesselSeries_recurrence (b x : ℝ) :
    realBesselSeries b x = b*realBesselSeries (b+1) x+x*realBesselSeries (b+2) x := by
  have e := congrArg re (regularizedHGFun_zero_singleton_eq_mul_add_mul (b:ℂ) (x:ℂ))
  simpa only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,realBesselSeries,ofReal_add,
    ofReal_one,ofReal_ofNat] using e

theorem realBesselSeries_zero (b : ℝ) : realBesselSeries b 0 = (Real.Gamma b)⁻¹ := by
  simp [realBesselSeries,regularizedHGFunCoeff,Gamma_ofReal,← ofReal_inv]

private theorem besselTerm_real (b x : ℝ) (n : ℕ) :
    (x:ℂ)^n*C 0 {(b:ℂ)} n = ((x^n/((n.factorial:ℝ)*Real.Gamma (b+(n:ℝ))):ℝ):ℂ) := by
  unfold regularizedHGFunCoeff
  simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.map_singleton,Multiset.prod_singleton,
    ofReal_div,ofReal_mul,ofReal_pow,ofReal_natCast,← Gamma_ofReal,ofReal_add,mul_one_div]

theorem besselSeries_ofReal (b x : ℝ) :
    Q 0 {(b:ℂ)} (x:ℂ) = (realBesselSeries b x:ℂ) := by
  let T (n : ℕ) := (x:ℂ)^n*C 0 {(b:ℂ)} n
  have hc : HasSum T (Q 0 {(b:ℂ)} (x:ℂ)) := by
    rw [besselSeries_eq_tsum]
    exact (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(b:ℂ)}) (x:ℂ)).hasSum
  have h := (hc.mapL imCLM).tsum_eq.symm
  change (Q 0 {(b:ℂ)} (x:ℂ)).im = ∑' n, (T n).im at h
  have E (n : ℕ) : (T n).im = 0 := by unfold T; rw [besselTerm_real,ofReal_im]
  simp_rw [E,tsum_zero] at h
  exact Complex.ext (by simp only [realBesselSeries,ofReal_re]) (by simpa only [ofReal_im] using h)

theorem realBesselSeries_pos {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    0 < realBesselSeries b x := by
  let q (n : ℕ) := x^n/((n.factorial:ℝ)*Real.Gamma (b+(n:ℝ)))
  let Qc (n : ℕ) := (x:ℂ)^n*C 0 {(b:ℂ)} n
  have e (n : ℕ) : Qc n = (q n:ℂ) := besselTerm_real b x n
  have hc : HasSum Qc (Q 0 {(b:ℂ)} (x:ℂ)) := by
    rw [besselSeries_eq_tsum]
    exact (summable_pow_mul_regularizedHGFunCoeff_zero (b := {(b:ℂ)}) (x:ℂ)).hasSum
  have hr : HasSum q (realBesselSeries b x) := by
    convert hc.mapL reCLM using 1
    · funext n
      change q n = (Qc n).re
      rw [e,ofReal_re]
    · rfl
  have qn (n : ℕ) : 0 ≤ q n := by
    unfold q
    exact div_nonneg (pow_nonneg hx _) (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
  rw [← hr.tsum_eq,hr.summable.tsum_eq_zero_add]
  exact add_pos_of_pos_of_nonneg (by unfold q; simp [inv_pos,Real.Gamma_pos_of_pos hb])
    (tsum_nonneg fun n => qn (n+1))

end GLZ.WaveNodes
