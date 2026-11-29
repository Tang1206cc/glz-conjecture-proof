module

public import GLZ.PoissonPhase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Comparison of the fast and slow logarithmic scales for the two
residue waves. The derivative is bounded in the logarithmic parameter. -/

@[expose] public section

namespace GLZ.NegativeClock

open Real

noncomputable def logNormalizerOnLog (t : ℝ) : ℝ := log (normalizer (exp t))

theorem logNormalizerOnLog_deriv (t : ℝ) :
    HasDerivAt logNormalizerOnLog (1-exp t*log (1+exp (-t))) t := by
  have H : HasDerivAt (fun t : ℝ => 1+exp (-t)) (-exp (-t)) t := by
    have e : HasDerivAt (fun x => exp (-x)) _ t :=
      (hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    simpa only [mul_neg, mul_one] using e.const_add 1
  have ep : 0 < 1+exp (-t) := by positivity
  have LL := H.log ep.ne'
  have D : HasDerivAt (fun t : ℝ => 2-(1+exp t)*log (1+exp (-t))) _ t :=
    (((hasDerivAt_exp t).const_add 1).mul LL).const_sub 2
  have E : logNormalizerOnLog = (fun t : ℝ => 2-(1+exp t)*log (1+exp (-t))) := by
    funext t
    rw [logNormalizerOnLog, normalizer, log_exp, one_div, exp_neg]
  rw [E]
  convert D using 1
  have s : (1+exp t)*(exp (-t)/(1+exp (-t))) = 1 := by
    rw [exp_neg]
    have p := exp_pos t
    field_simp
    ring
  linarith only [s, show (1+exp t)*(-exp (-t)/(1+exp (-t))) =
    -((1+exp t)*(exp (-t)/(1+exp (-t)))) by ring]

theorem logNormalizerOnLog_rate (t : ℝ) :
    0 ≤ 1-exp t*log (1+exp (-t)) ∧ 1-exp t*log (1+exp (-t)) ≤ 1 := by
  have ep := exp_pos (-t)
  have L := log_le_sub_one_of_pos (by positivity : 0 < 1+exp (-t))
  have bound := mul_le_mul_of_nonneg_left L (exp_pos t).le
  have e : exp t*exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have ln : 0 ≤ log (1+exp (-t)) := log_nonneg (by linarith)
  constructor
  · linarith
  · linarith [mul_nonneg (exp_pos t).le ln]

/-- The logarithm of the clock normalizer increases by at most the
difference of the logarithms of the wave parameters. -/
theorem log_normalizer_difference {b a : ℝ} (hb : 0 < b) (hle : b ≤ a) :
    0 ≤ log (normalizer a)-log (normalizer b) ∧
      log (normalizer a)-log (normalizer b) ≤ log a-log b := by
  have ha := hb.trans_le hle
  have hb₀ : log b ≤ log a := log_le_log hb hle
  have H : Monotone logNormalizerOnLog := by
    apply monotone_of_deriv_nonneg (fun t => (logNormalizerOnLog_deriv t).differentiableAt)
    intro t
    rw [(logNormalizerOnLog_deriv t).deriv]
    exact (logNormalizerOnLog_rate t).1
  have J : Monotone (fun t => t-logNormalizerOnLog t) := by
    have D (t : ℝ) := (hasDerivAt_id t).sub (logNormalizerOnLog_deriv t)
    apply monotone_of_deriv_nonneg (fun t => (D t).differentiableAt)
    intro t
    rw [(D t).deriv]
    exact sub_nonneg.mpr (logNormalizerOnLog_rate t).2
  have B := H hb₀
  have A := J hb₀
  simp only [logNormalizerOnLog, exp_log hb, exp_log ha] at A B
  constructor <;> linarith

theorem log_normalizer_reciprocal_difference {a : ℝ} (ha : 1 < a) :
    0 ≤ log (normalizer a)-log (normalizer a⁻¹) ∧
      log (normalizer a)-log (normalizer a⁻¹) ≤ 2*log a := by
  have ap : 0 < a := by linarith
  have L := log_normalizer_difference (inv_pos.mpr ap)
    ((inv_le_one_of_one_le₀ ha.le).trans ha.le)
  rw [log_inv] at L
  exact ⟨L.1, by linarith [L.2]⟩

end GLZ.NegativeClock
