module

public import GLZ.BetaFourier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The fast clock controls the entire domain of the left Beta formula.
Its negativity forces both absolute convergence and the small Beta
parameter used in the density estimate. -/

@[expose] public section

namespace GLZ.NegativeClock

open Real Set MeasureTheory

theorem log_two_lt : Real.log 2 < 7/10 := by
  have k := Real.sum_le_exp_of_nonneg (x := 7/10) (by norm_num) 4
  have p : (2:ℝ) < ∑ j ∈ Finset.range 4, (7/10:ℝ)^j/(j.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (p.trans_le k)

private theorem rate_lower {a t : ℝ} (ha : 1 ≤ a) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    (2/5:ℝ) ≤ rate a t := by
  have ap : 0 < a := by linarith
  have d : 0 < 1+a := by linarith
  have K : 4*a*t/(1+a)^2 ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos d 2)).2
    have h := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 4*a)
    nlinarith only [h,sq_nonneg (a-1)]
  have s : Real.sqrt (1+4*a*t/(1+a)^2) ≤ 3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  unfold rate
  apply (le_div_iff₀ (by positivity)).mpr
  have m := mul_le_mul_of_nonneg_left (show 1+Real.sqrt (1+4*a*t/(1+a)^2) ≤ 5/2 by linarith) d.le
  nlinarith only [m,ha]

private theorem clock_half_pos {a : ℝ} (ha : 1 ≤ a) : 0 < clock a (1/2) := by
  have ap : 0 < a := by linarith
  have C : Continuous (rate a) := by
    unfold rate
    fun_prop (disch := intro t; positivity)
  have D := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1/2)
    (continuous_const.intervalIntegrable 0 (1/2)) (C.intervalIntegrable 0 (1/2))
    (f := fun _ => (2/5:ℝ)) (fun _ h => rate_lower ha h)
  have cor : (1/5:ℝ) ≤ correction a (1/2) := by simpa [correction] using D
  have L := (log_normalizer_difference one_pos ha).1
  have one : Real.log (normalizer 1) = 2-2*Real.log 2 := by
    unfold normalizer
    rw [Real.log_exp]
    norm_num
  rw [one] at L
  unfold clock
  rw [Real.log_mul (show normalizer a ≠ 0 from (Real.exp_pos _).ne') (by norm_num),Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  linarith [log_two_lt]

theorem radius_lt_half_of_clock_nonpos {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ≤ 0) : r < 1/2 := by
  by_contra! hn
  have M := (clock_strictMono (show 0 < a by linarith)).monotoneOn
    (show (1/2:ℝ) ∈ Ioi 0 by norm_num) hr hn
  linarith [clock_half_pos ha]

theorem log_lower {a : ℝ} (ha : 1 ≤ a) : 2*(a-1) ≤ (a+1)*Real.log a := by
  let F (x : ℝ) := Real.log x-2*(x-1)/(x+1)
  have D (t : ℝ) (ht : 0 < t) :
      HasDerivAt F ((t-1)^2/(t*(t+1)^2)) t := by
    have p : 0 < t+1 := by positivity
    have h := (Real.hasDerivAt_log ht.ne').sub
      ((((hasDerivAt_id t).sub_const (1:ℝ)).const_mul 2).div ((hasDerivAt_id t).add_const 1) p.ne')
    change HasDerivAt F _ t at h
    convert h using 1
    simp only [id_eq,mul_one]
    field_simp [ht.ne',p.ne']
    ring
  have mono : MonotoneOn F (Ici (1:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    · exact fun x hx => (D x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact (D x (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have hx' : 0 < x := zero_lt_one.trans_le (interior_subset hx)
      exact div_nonneg (sq_nonneg _) (by positivity)
  have z : F 1 = 0 := by simp [F]
  have p := mono (show (1:ℝ) ∈ Ici 1 from le_rfl) ha ha
  rw [z] at p
  have e : 2*(a-1)/(a+1) ≤ Real.log a := sub_nonneg.mp p
  have E := (div_le_iff₀ (show 0 < a+1 by linarith)).mp e
  simpa only [mul_comm] using E

theorem clock_gap_pos {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hr' : r < 1) :
    0 < clock a r-a*clock a⁻¹ r := by
  rw [clock_reciprocal_gap (show 0 < a by linarith) hr]
  have h := mul_pos (sub_pos.mpr ha) (neg_pos.mpr (Real.log_neg hr hr'))
  nlinarith [log_lower ha.le]

theorem slow_clock_neg {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hc : clock a r ≤ 0) :
    clock a⁻¹ r < 0 := by
  have h := clock_gap_pos ha hr ((radius_lt_half_of_clock_nonpos ha.le hr hc).trans (by norm_num))
  have t : a*clock a⁻¹ r < 0 := by linarith
  exact neg_of_mul_neg_right t (by linarith)

theorem betaParameter_sq_lt_half_of_clock_nonpos {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hc : clock a r ≤ 0) : betaParameter a r ^ 2 < 1/2 := by
  have ap : 0 < a := by linarith
  have e : betaParameter a r ^ 2 = 4*a*r/(1+a)^2 := by
    rw [betaParameter,div_pow,mul_pow,Real.sq_sqrt (mul_pos ap hr).le]
    ring
  rw [e]
  have A : 4*a*r/(1+a)^2 ≤ r := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hr.le (sq_nonneg (a-1))]
  exact A.trans_lt (radius_lt_half_of_clock_nonpos ha.le hr hc)

end GLZ.NegativeClock
