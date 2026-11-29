module

public import GLZ.WaveSeries

/-! Before estimating tails, combine the slow and fast terms at the same
indices. The resulting positive central factor stays in every error bound. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset

private theorem attenuation {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (n k : ℕ) :
    n*t^n*(1-t^k) ≤ k*(1-t^n) := by
  have low : (n:ℝ)*t^n ≤ ∑ i ∈ range n, t^i := by
    calc _ = ∑ _ ∈ range n, t^n := by simp
         _ ≤ _ := sum_le_sum (fun i hi => pow_le_pow_of_le_one ht h1 (mem_range.mp hi).le)
  have up : (∑ i ∈ range k, t^i) ≤ (k:ℝ) := by
    calc _ ≤ ∑ _ ∈ range k,(1:ℝ) := sum_le_sum (fun i _ => pow_le_one₀ ht h1)
         _ = _ := by simp
  rw [← geom_sum_mul_neg t k,← geom_sum_mul_neg t n]
  have l := mul_le_mul low up (sum_nonneg (fun i _ => pow_nonneg ht i)) (sum_nonneg (fun i _ => pow_nonneg ht i))
  have e := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr h1)
  nlinarith only [e,show (∑ i ∈ range n,t^i)*(k:ℝ) = k*(∑ i ∈ range n,t^i) by ring]

noncomputable def amplitude (N : ℕ) (a : ℝ) (j k : ℕ) :=
  beta a j*gamma a j k + (-1:ℝ)^N*((a⁻¹)^N*(beta a⁻¹ j*gamma a⁻¹ j k))

noncomputable def centralFactor (N : ℕ) (a : ℝ) (j : ℕ) :=
  if Even N then 1+(a⁻¹)^(N+2*(j+1)) else 1-(a⁻¹)^N

theorem centralFactor_pos {a : ℝ} (ha : 1 < a) {N : ℕ} (hn : 0 < N) (j : ℕ) :
    0 < centralFactor N a j := by
  have ap : 0 < a := by linarith
  have tp := inv_pos.mpr ap
  unfold centralFactor
  split
  · positivity
  · exact sub_pos.mpr (pow_lt_one₀ tp.le (inv_lt_one_of_one_lt₀ ha) hn.ne')

private theorem paired {a : ℝ} (ha : 1 < a) (j k N : ℕ) :
    (a⁻¹)^(N+2*(j+1+k))*(beta a j*gamma a j k) ≤ (a⁻¹)^N*(beta a⁻¹ j*gamma a⁻¹ j k) ∧
    (a⁻¹)^N*(beta a⁻¹ j*gamma a⁻¹ j k) ≤ (a⁻¹)^N*(beta a j*gamma a j k) := by
  simpa only [pow_add,pow_mul,sq,div_eq_mul_inv] using paired_amplitude ha j k N

theorem amplitude_pos {a : ℝ} (ha : 1 < a) {N : ℕ} (hn : 0 < N) (j k : ℕ) :
    0 < amplitude N a j k := by
  have ap : 0 < a := by linarith
  have b := mul_pos (beta_pos ap j) (gamma_pos ap j k)
  have t := inv_pos.mpr ap
  have h := (paired ha j k N).2
  unfold amplitude
  rcases Nat.even_or_odd N with he | ho
  · rw [he.neg_one_pow,one_mul]
    positivity [beta_pos t j,gamma_pos t j k]
  · rw [ho.neg_one_pow,neg_one_mul]
    have small := pow_lt_one₀ t.le (inv_lt_one_of_one_lt₀ ha) hn.ne'
    linarith [mul_lt_mul_of_pos_right small b]

theorem central_lower {a : ℝ} (ha : 1 < a) (N j : ℕ) :
    centralFactor N a j * beta a j ≤ amplitude N a j 0 := by
  obtain ⟨l,h⟩ := paired ha j 0 N
  simp only [gamma,mul_one,Nat.add_zero] at l h
  simp only [centralFactor,amplitude,gamma,mul_one]
  rcases Nat.even_or_odd N with he | ho
  · rw [ite_eq_left he,he.neg_one_pow,one_mul]; linarith
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),ho.neg_one_pow,neg_one_mul]; linarith

/-- The upper bound uses the same positive scale as the central lower bound.
Here J is the zero-based central node and j the zero-based summation node. -/
theorem amplitude_upper {a : ℝ} (ha : 1 < a) {N : ℕ} (hN : 0 < N) (J j k : ℕ) :
    amplitude N a j k ≤
      (1+2*((max (J+1) (j+1)+k:ℕ):ℝ)/N)*centralFactor N a J*(beta a j*gamma a j k) := by
  let t := a⁻¹
  have ap : 0 < a := by linarith
  have tp : 0 < t := inv_pos.mpr ap
  have t1 : t ≤ 1 := (inv_lt_one_of_one_lt₀ ha).le
  let b := beta a j*gamma a j k
  let slow := t^N*(beta a⁻¹ j*gamma a⁻¹ j k)
  let m := max (J+1) (j+1)+k
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  have bp : 0 ≤ b := (mul_pos (beta_pos ap j) (gamma_pos ap j k)).le
  have scaled (i : ℕ) (hi : i ≤ m) : t^N*(1-t^(2*i)) ≤ (2*(m:ℝ)/N)*(1-t^N) := by
    have A := attenuation tp.le t1 N (2*i)
    have m0 : 0 ≤ 1-t^N := sub_nonneg.mpr (pow_le_one₀ tp.le t1)
    have im : ((2*i:ℕ):ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 2 hi)
    have el := mul_le_mul_of_nonneg_right im m0
    rw [div_mul_eq_mul_div,(le_div_iff₀ np)]
    linarith [A,el]
  have cm : (0:ℝ) ≤ 2*(m:ℝ)/N := by positivity
  obtain ⟨lo,up⟩ := paired ha j k N
  change t^(N+2*(j+1+k))*b ≤ slow at lo
  change slow ≤ t^N*b at up
  change b+(-1:ℝ)^N*slow ≤ (1+2*(m:ℝ)/N)*centralFactor N a J*b
  unfold centralFactor
  rcases Nat.even_or_odd N with he | ho
  · rw [he.neg_one_pow,one_mul,ite_eq_left he]
    change b+slow ≤ (1+2*(m:ℝ)/N)*(1+t^(N+2*(J+1)))*b
    apply le_trans (add_le_add (le_refl b) up)
    rw [← one_add_mul]
    apply mul_le_mul_of_nonneg_right _ bp
    have D := scaled (J+1) (by dsimp [m]; omega)
    rw [pow_add]
    nlinarith [mul_nonneg cm (pow_nonneg tp.le N),mul_nonneg cm (mul_nonneg (pow_nonneg tp.le N) (pow_nonneg tp.le (2*(J+1))))]
  · rw [ho.neg_one_pow,neg_one_mul,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    change b + -slow ≤ (1+2*(m:ℝ)/N)*(1-t^N)*b
    have D := scaled (j+1+k) (by dsimp [m]; omega)
    have E : 1-t^(N+2*(j+1+k)) ≤ (1+2*(m:ℝ)/N)*(1-t^N) := by rw [pow_add]; linarith [D]
    linarith [mul_le_mul_of_nonneg_right E bp]

theorem paired_term (a v r : ℝ) (N j k : ℕ) :
    term N a v r j k + term N a⁻¹ (-(v*a⁻¹)) r j k =
      (-1:ℝ)^(j+1)*(v*((j:ℝ)+1))^N*r^(j+1+k)*amplitude N a j k := by
  simp only [term,amplitude,show -(v*a⁻¹)=(-1:ℝ)*(v*a⁻¹) by ring,mul_pow,pow_add]
  ring

end GLZ.WaveNodes
