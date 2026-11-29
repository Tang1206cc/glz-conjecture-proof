module

public import GLZ.WaveBounds
public import GLZ.NegativeClock
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform comparison of the central amplitudes. A telescoping trapezoid
bound for log(1+t/ρ) reduces the whole estimate to the ordinary integer
Stirling sequence. The constants are independent of the velocity ratio. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset Real

private noncomputable def sample (ρ : ℝ) (n : ℕ) := log (1+(n:ℝ)/ρ)
private noncomputable def integral (ρ : ℝ) (n : ℕ) := (ρ+n)*sample ρ n - n
private noncomputable def logSum (ρ : ℝ) (n : ℕ) := ∑ k ∈ range n, sample ρ (k+1)

private theorem one_step_log {t : ℝ} (ht : 0 < t) :
    t*log (1+1/t) ≤ 1 ∧ 1 ≤ (t+1/2)*log (1+1/t) := by
  have upper := log_le_sub_one_of_pos (show 0 < 1+1/t by positivity)
  have x : 0 < 1/(2*t+1) := by positivity
  have x1 : 1/(2*t+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have lo := sum_range_le_log_div x.le x1 1
  rw [show (1+1/(2*t+1))/(1-1/(2*t+1)) = 1+1/t by field_simp; ring] at lo
  norm_num only [sum_range_one,Nat.mul_zero,Nat.zero_add,Nat.cast_one,mul_zero,zero_add,pow_one,div_one] at lo
  constructor
  · have H := mul_le_mul_of_nonneg_left upper ht.le
    linarith [div_mul_cancel₀ (1:ℝ) ht.ne']
  · have H := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*t+1 by positivity)
    nlinarith [show (2*t+1)*(1/(2*t+1)) = 1 from mul_one_div_cancel (by positivity)]

private theorem increment {ρ : ℝ} (hp : 0 < ρ) (n : ℕ) :
    (sample ρ n+sample ρ (n+1))/2 ≤ integral ρ (n+1)-integral ρ n ∧
    integral ρ (n+1)-integral ρ n ≤ sample ρ (n+1) := by
  let t : ℝ := ρ+n
  have ht : 0 < t := by dsimp [t]; positivity
  have ep : 0 < 1+(n:ℝ)/ρ := by positivity
  have ed : 0 < 1+1/t := by positivity
  have eq : sample ρ (n+1) = sample ρ n + log (1+1/t) := by
    rw [sample,sample,← log_mul ep.ne' ed.ne']
    congr 1
    dsimp [t]
    push_cast
    field_simp
    ring
  obtain ⟨up,lo⟩ := one_step_log ht
  simp only [integral,eq,Nat.cast_add_one,show ρ+((n:ℝ)+1)=t+1 by dsimp [t]; ring,← show t=ρ+n from rfl]
  constructor <;> nlinarith

private theorem logSum_bounds {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    integral ρ n ≤ logSum ρ n ∧ logSum ρ n ≤ integral ρ n + sample ρ n/2 := by
  induction n with
  | zero => simp [integral,logSum,sample]
  | succ n ih =>
    have H := increment hρ n
    have e : logSum ρ (n+1) = logSum ρ n+sample ρ (n+1) := sum_range_succ _ _
    rw [e]
    constructor <;> linarith [ih.1,ih.2,H.1,H.2]

private theorem log_beta {a : ℝ} (ha : 0 < a) (j : ℕ) :
    log (beta a j) = ((j:ℝ)+1)*log (j+1)-log ((j+1).factorial:ℝ)-logSum (a*(j+1)) (j+1) := by
  have ow (k : ℕ) : 0 < other a j k := by unfold other; positivity
  have fac : (0:ℝ) < j.factorial := by positivity
  have z : 0 < (j:ℝ)+1 := by positivity
  rw [beta,log_mul (by positivity) (prod_pos (fun k _ => ow k)).ne',log_div (by positivity) fac.ne',Real.log_pow,
    log_prod (fun k _ => (ow k).ne'),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,log_mul z.ne' fac.ne']
  have e : (∑ k ∈ range (j+1),log (other a j k)) = -logSum (a*(j+1)) (j+1) := by
    simp [other,logSum,sample]
  rw [e]
  ring

noncomputable def logNormalized (a : ℝ) (j : ℕ) :=
  log (beta a j) + log ((j:ℝ)+1)/2 - ((j:ℝ)+1)*log (NegativeClock.normalizer a)

private theorem logNormalized_eq {a : ℝ} (ha : 0 < a) (j : ℕ) :
    logNormalized a j = -log (Stirling.stirlingSeq (j+1)) - log 2 / 2 +
      (integral (a*(j+1)) (j+1) - logSum (a*(j+1)) (j+1)) := by
  let n : ℝ := (j:ℝ)+1
  have hn : 0 < n := by dsimp [n]; positivity
  have e : sample (a*n) (j+1) = log (1+1/a) := by
    unfold sample
    rw [Nat.cast_add_one]
    change log (1+n/(a*n)) = _
    rw [div_mul_cancel_right₀ hn.ne',one_div]
  rw [logNormalized,log_beta ha,NegativeClock.normalizer,log_exp,Stirling.log_stirlingSeq_formula,
    integral,← show n=(j:ℝ)+1 from rfl,e,Nat.cast_add_one,← show n=(j:ℝ)+1 from rfl,
    log_mul (by norm_num : (2:ℝ) ≠ 0) hn.ne',log_div hn.ne' (Real.exp_pos _).ne',log_exp]
  ring

/-- The central amplitude relative to K^j/√j has uniform multiplicative
spread at most e/√π for all a ≥ 1 and all positive physical node numbers. -/
theorem logNormalized_bounds {a : ℝ} (ha : 1 ≤ a) (j : ℕ) :
    -1-log 2/2 ≤ logNormalized a j ∧
    logNormalized a j ≤ -log Real.pi/2-log 2/2 := by
  have ap : 0 < a := by linarith
  let n : ℝ := (j:ℝ)+1
  have np : 0 < n := by dsimp [n]; positivity
  have integralBound := logSum_bounds (mul_pos ap np) (j+1)
  have endBound : sample (a*n) (j+1) ≤ log 2 := by
    unfold sample
    rw [Nat.cast_add_one]
    change log (1+n/(a*n)) ≤ _
    rw [div_mul_cancel_right₀ np.ne',← one_div]
    apply Real.log_le_log (by positivity)
    linarith [(div_le_one ap).mpr ha]
  have lower := Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos)
    (Stirling.sqrt_pi_le_stirlingSeq (n := j+1) (by omega))
  have sup := Stirling.stirlingSeq'_antitone (show 0 ≤ j from Nat.zero_le j)
  change Stirling.stirlingSeq (j+1) ≤ Stirling.stirlingSeq 1 at sup
  rw [Stirling.stirlingSeq_one] at sup
  have upper := Real.log_le_log (Stirling.stirlingSeq'_pos j) sup
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_sqrt (by norm_num)] at upper
  rw [Real.log_sqrt Real.pi_pos.le] at lower
  rw [logNormalized_eq ap]
  change -1-log 2/2 ≤ -log (Stirling.stirlingSeq (j+1))-log 2/2+
    (integral (a*n) (j+1)-logSum (a*n) (j+1)) ∧ _
  constructor <;> linarith [integralBound.1,integralBound.2]

theorem beta_normalized_ratio {a : ℝ} (ha : 1 ≤ a) (i j : ℕ) :
    beta a i*Real.sqrt (i+1)/(NegativeClock.normalizer a)^(i+1) ≤
      (154/100)*(beta a j*Real.sqrt (j+1)/(NegativeClock.normalizer a)^(j+1)) := by
  have ap : 0 < a := by linarith
  have kp : 0 < NegativeClock.normalizer a := exp_pos _
  have eq (k : ℕ) : exp (logNormalized a k) =
      beta a k*sqrt (k+1)/(NegativeClock.normalizer a)^(k+1) := by
    rw [logNormalized,exp_sub,exp_add,exp_log (beta_pos ap _),
      ← log_sqrt (by positivity : (0:ℝ) ≤ k+1),exp_log (by positivity),
      ← Nat.cast_add_one,exp_nat_mul,exp_log kp]
  have le : logNormalized a i - logNormalized a j ≤ 1-log Real.pi/2 := by
    linarith [(logNormalized_bounds ha i).2,(logNormalized_bounds ha j).1]
  have e := exp_le_exp.mpr le
  rw [exp_sub,exp_sub,← log_sqrt pi_pos.le,exp_log (Real.sqrt_pos.mpr pi_pos)] at e
  have hp : (177/100:ℝ) < sqrt Real.pi := by
    nlinarith [sq_sqrt pi_pos.le,sqrt_nonneg Real.pi,pi_gt_d2]
  have constant : exp 1 / sqrt Real.pi ≤ 154/100 := by
    apply (div_le_iff₀ (sqrt_pos.mpr pi_pos)).mpr
    linarith [exp_one_lt_d9]
  rw [← eq i,← eq j]
  exact (div_le_iff₀ (exp_pos _)).mp (e.trans constant)

end GLZ.WaveNodes
