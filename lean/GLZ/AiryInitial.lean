module

public import GLZ.AiryODE
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Rational enclosures for the two initial moments. Integrate the
exponential Taylor polynomial on [0,4] and bound both remainders. -/

@[expose] public section

namespace GLZ.AirySeries

open Filter Finset MeasureTheory Set
open scoped Interval Topology

private theorem exp_iterated (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
  simpa only [one_mul,one_pow] using iteratedDeriv_exp_const_mul n 1

private theorem exp_negative_error (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    |Real.exp x-∑ k ∈ range (n+1), x^k/(k.factorial:ℝ)| ≤
      |x|^(n+1)/((n+1).factorial:ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hn
  · have S : (∑ k ∈ range (n+1), (0:ℝ)^k/(k.factorial:ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · norm_num
      · intro k _ hk
        simp [zero_pow hk]
      · intro hn
        exact (hn (mem_range.mpr (Nat.succ_pos n))).elim
    simp only [S,Real.exp_zero,sub_self,abs_zero]
    positivity
  have hx0 : (0:ℝ) ≠ x := ne_of_gt hn
  have T : taylorWithinEval Real.exp n (uIcc 0 x) 0 x =
      ∑ k ∈ range (n+1), x^k/(k.factorial:ℝ) := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx0)
      Real.contDiff_exp.contDiffAt left_mem_uIcc,exp_iterated,Real.exp_zero,
      smul_eq_mul,mul_one,sub_zero,div_eq_mul_inv,mul_comm]
  obtain ⟨t,ht,E⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx0
    Real.contDiff_exp.contDiffOn
  rw [uIoo_of_ge hn.le] at ht
  rw [T,exp_iterated,sub_zero] at E
  rw [E,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_pow,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) _) (Real.exp_le_one_iff.mpr ht.2.le)

private def integratedPoly (j : ℕ) : ℚ :=
  ∑ k ∈ range 101, (-1/3:ℚ)^k*(4:ℚ)^(j+3*k+1)/((k.factorial:ℚ)*((j+3*k+1:ℕ):ℚ))

private theorem integrated_polynomial (j : ℕ) :
    (∫ t in (0:ℝ)..4, t^j*∑ k ∈ range 101, (-(1/3:ℝ)*t^3)^k/(k.factorial:ℝ)) =
      (integratedPoly j:ℝ) := by
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [integratedPoly,Rat.cast_sum]
    apply sum_congr rfl
    intro k _
    have e (t : ℝ) : t^j*((-(1/3:ℝ)*t^3)^k/(k.factorial:ℝ)) =
        ((-1/3:ℝ)^k/(k.factorial:ℝ))*t^(j+3*k) := by
      rw [mul_pow,← pow_mul,pow_add]
      ring
    simp_rw [e,intervalIntegral.integral_const_mul,_root_.integral_pow]
    push_cast
    rw [zero_pow (by omega : j+3*k+1 ≠ 0),sub_zero]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · intro k _
    exact (by fun_prop : Continuous (fun t : ℝ => t^j*((-(1/3:ℝ)*t^3)^k/(k.factorial:ℝ)))).intervalIntegrable _ _

private theorem exp_cut_le : Real.exp (-(1/3:ℝ)*4^3) < 1/10000000 := by
  have E := Real.pow_div_factorial_le_exp ((1/3:ℝ)*4^3) (by norm_num) 12
  have P : (10000000:ℝ) < ((1/3:ℝ)*4^3)^12/(((12:ℕ).factorial):ℝ) := by norm_num [Nat.factorial]
  rw [neg_mul,Real.exp_neg]
  rw [← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (P.trans_le E)

private theorem tail_cubic_integral :
    (∫ t in Ioi (4:ℝ), t^2*Real.exp (-(1/3:ℝ)*t^3)) = Real.exp (-(1/3:ℝ)*4^3) := by
  have I : IntegrableOn (fun t : ℝ => t^2*Real.exp (-(1/3:ℝ)*t^3)) (Ioi 0) := by
    simpa only [show (2:ℝ) = (2:ℕ) by norm_num,show (3:ℝ) = (3:ℕ) by norm_num,
      Real.rpow_natCast] using (integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 3) (s := 2) (b := 1/3) (by norm_num) (by norm_num) (by norm_num))
  have D (t : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-(1/3:ℝ)*u^3))
      (t^2*Real.exp (-(1/3:ℝ)*t^3)) t := by
    have d : HasDerivAt (fun u : ℝ => -(1/3:ℝ)*u^3) (-t^2) t := by
      convert ((hasDerivAt_id t).pow 3).const_mul (-(1/3:ℝ)) using 1 <;>
        norm_num [id]; ring
    convert d.exp.neg using 1
    ring
  have L : Tendsto (fun t : ℝ => -Real.exp (-(1/3:ℝ)*t^3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_zero] using
      (Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1/3:ℝ) < 0))).neg
  simpa only [zero_sub,neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (a := (4:ℝ)) (fun t _ => D t)
      (I.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 4))) L

private theorem moment_error (j : Fin 2) :
    integratedPoly j.val-(1/10000000000:ℝ) ≤ cubicMoment j.val ∧
      cubicMoment j.val ≤ integratedPoly j.val+(1/10000000000:ℝ)+1/40000000 := by
  let f (t : ℝ) := t^j.val*Real.exp (-(1/3:ℝ)*t^3)
  let p (t : ℝ) := t^j.val*∑ k ∈ range 101, (-(1/3:ℝ)*t^3)^k/(k.factorial:ℝ)
  have hf : IntegrableOn f (Ioi 0) := by
    simpa only [f,Real.rpow_natCast,show (3:ℝ) = (3:ℕ) by norm_num] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := (j.val:ℝ)) (b := 1/3)
        (by linarith [(Nat.cast_nonneg j.val : 0 ≤ (j.val:ℝ))]) (by norm_num) (by norm_num))
  have cf : Continuous f := by unfold f; fun_prop
  have cp : Continuous p := by unfold p; fun_prop
  have fold : cubicMoment j.val = (∫ t in (0:ℝ)..4, f t)+(∫ t in Ioi 4, f t) := by
    rw [cubicMoment,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4)]
    change (∫ t in Ioi (0:ℝ), f t) = _
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set fun t x => x.1) (hf.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 4))),
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 4)]
  have E (t : ℝ) (h : t ∈ uIoc (0:ℝ) 4) :
      ‖f t-p t‖ ≤ 1/40000000000 := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 4)] at h
    have h1 : 0 ≤ t := h.1.le
    have h2 : t ≤ 4 := h.2
    have g : t^j.val ≤ 4 := by
      have hj : j.val ≤ 1 := by have := j.isLt; omega
      exact (pow_le_pow_left₀ h1 h2 _).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
    have p0 : -(1/3:ℝ)*t^3 ≤ 0 := by nlinarith [pow_nonneg h1 3]
    have h4 : |-(1/3:ℝ)*t^3| ≤ 64/3 := by
      rw [abs_of_nonpos p0]
      nlinarith [pow_le_pow_left₀ h1 h2 3]
    have error := exp_negative_error 100 p0
    change |t^j.val*Real.exp (-(1/3:ℝ)*t^3)-t^j.val*∑ k ∈ range 101,
      (-(1/3:ℝ)*t^3)^k/(k.factorial:ℝ)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg h1 _)]
    calc
      _ ≤ 4*((64/3:ℝ)^(101:ℕ)/(((101:ℕ).factorial):ℝ)) :=
        mul_le_mul g (error.trans (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) h4 _) (by positivity))) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [Nat.factorial]
  have e := intervalIntegral.norm_integral_le_of_norm_le_const E
  rw [intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cp.intervalIntegrable _ _),
    show (∫ t in (0:ℝ)..4, p t) = (integratedPoly j.val:ℝ) from integrated_polynomial j.val] at e
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at e
  have TN : 0 ≤ ∫ t in Ioi (4:ℝ), f t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (4:ℝ))]
      with t (ht4 : 4 < t)
    exact mul_nonneg (pow_nonneg (by linarith : 0 ≤ t) _) (Real.exp_pos _).le
  have TB : (∫ t in Ioi (4:ℝ), f t) ≤ 1/40000000 := by
    have I : IntegrableOn (fun t : ℝ => t^2*Real.exp (-(1/3:ℝ)*t^3)) (Ioi 4) := by
      exact (by
        simpa only [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,show (3:ℝ) = (3:ℕ) by norm_num] using
          (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 2) (b := 1/3)
            (by norm_num) (by norm_num) (by norm_num)) :
        IntegrableOn (fun t : ℝ => t^2*Real.exp (-(1/3:ℝ)*t^3)) (Ioi 0)).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 4))
    calc
      _ ≤ ∫ t in Ioi (4:ℝ), (1/4:ℝ)*(t^2*Real.exp (-(1/3:ℝ)*t^3)) := by
        apply integral_mono_ae (hf.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 4))) (I.const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (4:ℝ))]
          with t (ht4 : 4 < t)
        have h : t^j.val ≤ (1/4:ℝ)*t^2 := by
          fin_cases j <;> norm_num <;> nlinarith [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr ht4.le)]
        exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by ring)
      _ = (1/4:ℝ)*Real.exp (-(1/3:ℝ)*4^3) := by rw [integral_const_mul,tail_cubic_integral]
      _ ≤ _ := by linarith [exp_cut_le]
  rw [fold]
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2]

theorem cubicMoment_zero_bounds :
    (12878993/10000000:ℝ) < cubicMoment 0 ∧ cubicMoment 0 < (12878994/10000000:ℝ) := by
  have lo : (12878993/10000000:ℚ) < integratedPoly 0-(1/10000000000:ℚ) := by decide +kernel
  have hi : integratedPoly 0+(1/10000000000:ℚ)+1/40000000 < 12878994/10000000 := by decide +kernel
  have E := moment_error (0:Fin 2)
  change (integratedPoly 0:ℝ)-1/10000000000 ≤ cubicMoment 0 ∧
    cubicMoment 0 ≤ (integratedPoly 0:ℝ)+1/10000000000+1/40000000 at E
  have lc : (12878993/10000000:ℝ) < (integratedPoly 0:ℝ)-1/10000000000 := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr lo
  have uc : (integratedPoly 0:ℝ)+1/10000000000+1/40000000 < 12878994/10000000 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr hi
  exact ⟨lc.trans_le E.1,E.2.trans_lt uc⟩

theorem cubicMoment_one_bounds :
    (9388929/10000000:ℝ) < cubicMoment 1 ∧ cubicMoment 1 < (9388930/10000000:ℝ) := by
  have lo : (9388929/10000000:ℚ) < integratedPoly 1-(1/10000000000:ℚ) := by decide +kernel
  have hi : integratedPoly 1+(1/10000000000:ℚ)+1/40000000 < 9388930/10000000 := by decide +kernel
  have E := moment_error (1:Fin 2)
  change (integratedPoly 1:ℝ)-1/10000000000 ≤ cubicMoment 1 ∧
    cubicMoment 1 ≤ (integratedPoly 1:ℝ)+1/10000000000+1/40000000 at E
  have lc : (9388929/10000000:ℝ) < (integratedPoly 1:ℝ)-1/10000000000 := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr lo
  have uc : (integratedPoly 1:ℝ)+1/10000000000+1/40000000 < 9388930/10000000 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr hi
  exact ⟨lc.trans_le E.1,E.2.trans_lt uc⟩

end GLZ.AirySeries
