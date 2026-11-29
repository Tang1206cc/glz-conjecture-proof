module

public import GLZ.PoissonAmplitudeChange
public import GLZ.PoissonSign

/-! The small difference of the slow and fast waves in an odd order
is controlled on its actual cancellation scale. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock GLZ.PoissonWeights

private theorem exp_neg_mul_le_one_sub (l : ℝ) : l*Real.exp (-l) ≤ 1-Real.exp (-l) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp l) (Real.exp_pos (-l)).le
  rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

private theorem first_odd_amplitude {A B ρ : ℂ} {ε : ℝ} (εp : 0 < ε)
    (hA : ‖A-1‖ ≤ 1/5) (hp : ‖1-ρ‖ ≤ (5/4)*ε) (hr : ε ≤ (1-ρ).re)
    (hd : ‖ρ*(A-B)‖ ≤ ε/10) :
    ε/5 ≤ (A-ρ*B).re ∧ ‖A-ρ*B‖ ≤ 3*ε := by
  have id : A-ρ*B = (1-ρ)+((1-ρ)*(A-1)+ρ*(A-B)) := by ring
  let E := (1-ρ)*(A-1)+ρ*(A-B)
  have e : ‖E‖ ≤ (7/20)*ε := calc
    _ ≤ ‖1-ρ‖*‖A-1‖+‖ρ*(A-B)‖ := by
      simpa only [E,norm_mul] using norm_add_le ((1-ρ)*(A-1)) (ρ*(A-B))
    _ ≤ _ := by linarith [mul_le_mul hp hA (norm_nonneg _) (by positivity : 0 ≤ (5/4)*ε)]
  change A-ρ*B = (1-ρ)+E at id
  rw [id,add_re]
  refine ⟨?_,?_⟩
  · linarith [(abs_le.mp ((abs_re_le_norm E).trans e)).1]
  · linarith [norm_add_le (1-ρ) E]

theorem fourier_probe_sign_odd {N j : ℕ} (hN : 400 ≤ N) (hl : cut N < j) (hj : j ≤ N)
    (parity : Odd N) {a : ℝ} (ha : 1 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  by_cases h2 : 2 < a
  · exact fourier_probe_sign_large_a hN hl hj ha h2 hH
  let r := probe N a ha j
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  let p := Real.log a
  let L := M*p
  let ε := 1-Real.exp (-L)
  let A (k : ℕ) := meanAmplitude a r M (positiveFrequency H k)
  let B (k : ℕ) := meanAmplitude a⁻¹ r M (positiveFrequency H' k)
  let ρ (k : ℕ) := slowRatio M p H H' k
  have ap : 0 < a := zero_lt_one.trans ha
  have pp : 0 < p := Real.log_pos ha
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have M400 : 400 ≤ M := by dsimp [M,shape]; linarith
  have mp : 0 < M := by linarith
  have Lp : 0 < L := mul_pos mp pp
  have εp : 0 < ε := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Lp))
  have rp : 0 < r := probe_pos N j ha
  obtain ⟨rsmall,H8⟩ := near_origin_size hN ha.le rp hH
  obtain ⟨low,high⟩ := logScale_reciprocal_difference ha rp
  change 8 ≤ H at H8
  change 0 ≤ H'-H at low
  change H'-H ≤ 2*p at high
  have Hp : 0 < H := by linarith
  have hh : H ≤ H' := by linarith
  have W : H^2 ≤ (81/16)*(N:ℝ) := window_after_cut hN hl hj ha Hp.le
  have hf := first_frequency_width hN Hp.le W Hp.le (show H ≤ H+2 by linarith)
  have near : ‖A 0-1‖ ≤ 1/5 := meanAmplitude_first_close hN (by linarith) rp.le rsmall
    (by simpa only [positiveFrequency_re] using H8) hf
  have en : Real.exp (-p) = a⁻¹ := by dsimp only [p]; rw [Real.exp_neg,Real.exp_log ap]
  have ep : Real.exp p = a := Real.exp_log ap
  have ab (t : ℝ) (ht : t ∈ Icc (-p) p) : 1/2 ≤ Real.exp t := by
    have two : 1/2 ≤ a⁻¹ := by rw [one_div]; exact inv_anti₀ ap (le_of_not_gt h2)
    exact two.trans (en ▸ Real.exp_le_exp.mpr ht.1)
  have wb (t : ℝ) (ht : t ∈ Icc (-p) p) : H ≤ logScale (Real.exp t) r := by
    have e : Real.exp t ≤ a := (Real.exp_le_exp.mpr ht.2).trans_eq ep
    exact sub_nonneg.mp (logScale_difference (Real.exp_pos t) e rp).1
  have lip (k : ℕ) : ‖A k-B k‖ ≤ 40*p := by
    have h := meanAmplitude_parameter_change hN rp rsmall H8
      (show -p ≤ p by linarith) ab wb k
    rw [en,ep] at h
    exact h.trans_eq (by ring)
  have R (k : ℕ) : ‖ρ k‖ ≤ Real.exp (-L) :=
    slowRatio_norm_le mp.le pp.le Hp hh high k
  have R1 (k : ℕ) : ‖1-ρ k‖ ≤ (5/4)*ε := by
    have s := slowRatio_sub_one_le mp pp Hp hh high k
    have d : 2/H ≤ (1/4:ℝ) := (div_le_iff₀ Hp).mpr (by linarith)
    exact s.trans (mul_le_mul_of_nonneg_right (by linarith) εp.le)
  have RL (k : ℕ) : ε ≤ (1-ρ k).re := by
    rw [sub_re,one_re]
    exact sub_le_sub_left ((re_le_norm _).trans (R k)) 1
  have C (k : ℕ) : ‖ρ k*(A k-B k)‖ ≤ ε/10 := by
    have b : 40*p ≤ L/10 := by
      have m := mul_le_mul_of_nonneg_right M400 pp.le
      dsimp only [L]
      linarith
    have g : L*Real.exp (-L) ≤ ε := exp_neg_mul_le_one_sub L
    rw [norm_mul]
    calc
      _ ≤ Real.exp (-L)*(40*p) := mul_le_mul (R k) (lip k) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (-L)*(L/10) := mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
      _ ≤ _ := by linarith
  have id (k : ℕ) : combinedAmplitude N a r k = A k-ρ k*B k := by
    simp only [combinedAmplitude,parity.neg_one_pow,neg_one_mul]
    change A k+-ρ k*B k = A k-ρ k*B k
    ring
  have head := first_odd_amplitude εp near (R1 0) (RL 0) (C 0)
  apply mode_criterion hN hl hj ha hH εp
  · change ε/5 ≤ (combinedAmplitude N a r 0).re
    rw [id]
    exact head.1
  · change ‖combinedAmplitude N a r 0‖ ≤ 3*ε
    rw [id]
    exact head.2
  · dsimp only
    intro k
    let n := k+1
    change ‖combinedAmplitude N a r n‖ ≤ 32*ε
    rw [id]
    have wr : A n-ρ n*B n = (1-ρ n)*A n+ρ n*(A n-B n) := by ring
    have D : ‖A n‖ ≤ 16 := meanAmplitude_le_sixteen hN (by linarith) rp.le rsmall
      (by simpa only [positiveFrequency_re] using H8)
    rw [wr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (1-ρ n) (A n)]
    linarith [mul_le_mul (R1 n) D (norm_nonneg _) (by positivity : 0 ≤ (5/4)*ε), C n]

/-- The near-origin Fourier window has the prescribed alternating signs
for every positive spectral parameter and every N at least 400. -/
theorem fourier_probe_sign {N j : ℕ} (hN : 400 ≤ N) (hl : cut N < j) (hj : j ≤ N)
    {a : ℝ} (ha : 1 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  rcases Nat.even_or_odd N with h | h
  · exact fourier_probe_sign_even hN hl hj h ha hH
  · exact fourier_probe_sign_odd hN hl hj h ha hH

end GLZ.WaveNodes
