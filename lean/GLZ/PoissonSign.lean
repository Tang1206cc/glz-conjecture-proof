module

public import GLZ.WaveCombination
public import GLZ.PoissonProjection

/-! A first-mode criterion for the actual pencil and its application in
the even orders and when the fast wave controls both parities. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.PoissonWeights

theorem mode_criterion {N j : ℕ} (hN : 400 ≤ N) (hlo : cut N < j) (hi : j ≤ N)
    {a : ℝ} (ha : 1 < a)
    (hH : let r := probe N a ha j
     let H := logScale a r
     Real.log (16*(N:ℝ)) ≤ H)
    {ε : ℝ} (εp : 0 < ε)
    (hA : let r := probe N a ha j
     ε/5 ≤ (combinedAmplitude N a r 0).re)
    (hAn : let r := probe N a ha j
     ‖combinedAmplitude N a r 0‖ ≤ 3*ε)
    (hTail : let r := probe N a ha j
     ∀ k : ℕ, ‖combinedAmplitude N a r (k+1)‖ ≤ 32*ε) :
    let r := probe N a ha j
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  let r := probe N a ha j
  let H := logScale a r
  let M := shape N
  let W := positiveFrequency H 0
  let V := W⁻¹^(M:ℂ)
  let D := ‖W‖^(-M)
  let A := combinedAmplitude N a r 0
  let B (k : ℕ) := combinedMode N a r (k+1)/V
  let θ := M*(Real.arctan (Real.pi/(-clock a r))-Real.arctan (Real.pi/H))
  have rp : 0 < r := probe_pos N j ha
  obtain ⟨_,H8⟩ := near_origin_size hN ha.le rp hH
  change 8 ≤ H at H8
  change ε/5 ≤ A.re at hA
  change ‖A‖ ≤ 3*ε at hAn
  change ∀ k : ℕ, ‖combinedAmplitude N a r (k+1)‖ ≤ 32*ε at hTail
  have hwidth := window_after_cut hN hlo hi ha (show 0 ≤ H by linarith)
  change H^2 ≤ (81/16)*(N:ℝ) at hwidth
  have t := clock_phase_error hN ha.le rp hH
  change 0 ≤ θ ∧ θ < 1/250 at t
  have absθ : |θ| ≤ 1/250 := by rw [abs_of_nonneg t.1]; exact t.2.le
  have dp : 0 < D := Real.rpow_pos_of_pos (norm_pos_iff.mpr (positiveFrequency_ne _ _)) _
  have vn : ‖V‖ = D := by
    dsimp only [V,D]
    rw [norm_cpow_real,norm_inv,Real.rpow_neg_eq_inv_rpow]
  have vz : V ≠ 0 := norm_pos_iff.mp (vn.symm ▸ dp)
  have bnd (k : ℕ) : ‖B k‖ ≤ 32*ε*PoissonWeights.weight N H k := by
    change ‖(positiveFrequency H (k+1))⁻¹^(M:ℂ)*combinedAmplitude N a r (k+1)/V‖ ≤ _
    rw [norm_div,norm_mul,carrier_weight,vn]
    calc
      _ = PoissonWeights.weight N H k*‖combinedAmplitude N a r (k+1)‖ := by
        change D*_*_/D = _
        field_simp
      _ ≤ _ := by
        rw [mul_comm (32*ε)]
        exact mul_le_mul_of_nonneg_left (hTail k) (by unfold PoissonWeights.weight; positivity)
  have S : Summable B := ((sum_higher_modes hN hwidth).1.mul_left (32*ε)).of_norm_bounded bnd
  have e (k : ℕ) : V*B k = combinedMode N a r (k+1) := by
    dsimp only [B]
    rw [mul_comm,div_mul_cancel₀ _ vz]
  have hz : HasSum (fun k : ℕ => combinedMode N a r (k+1)) (V*(∑' k, B k)) :=
    (S.hasSum.mul_left V).congr_fun (fun k => (e k).symm)
  have series : (∑' k : ℕ, combinedMode N a r k) = V*(A+∑' k, B k) := by
    rw [hz.zero_add.tsum_eq]
    change V*A+V*(∑' k, B k) = _
    ring
  have p := positive_projection hN hwidth absθ εp A B hA hAn bnd
  have phase := carrier_at_fourier_probe hN hlo hi ha hH
  change (-1:ℂ)^j*V = (D:ℂ)*Complex.exp (I*(θ:ℂ)) at phase
  have sign : 0 < (-1:ℝ)^j*(∑' k : ℕ, combinedMode N a r k).re := by
    rw [← show ((-1:ℂ)^j*(∑' k : ℕ, combinedMode N a r k)).re =
      (-1:ℝ)^j*(∑' k : ℕ, combinedMode N a r k).re by
        have c : (-1:ℂ)^j = (((-1:ℝ)^j:ℝ):ℂ) := by
          simp only [ofReal_pow,ofReal_neg,ofReal_one]
        rw [c,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]]
    rw [series,← mul_assoc,phase,mul_assoc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos dp p
  obtain ⟨size,fast,slow⟩ := FourierDomain hN ha rp hH
  have P := pencil_combined_modes ha rp size (show 0 < N by omega) fast slow
  let C := (1+r)^(2*N+1)*(2*((a/(a-1))^N*Real.exp (prefactorLog a)*Real.Gamma M))
  have Cp : 0 < C := by
    dsimp only [C]
    have ap : 0 < a := by linarith
    have a1 := sub_pos.mpr ha
    have g := Real.Gamma_pos_of_pos (show 0 < M by dsimp [M,shape]; positivity)
    positivity
  let Z := (∑' k : ℕ, combinedMode N a r k).re
  let Pval := (pencil N (a/(a-1)^2)).eval (-r)
  have eq : C*Z = -r*Pval := P
  have F : C*((-1:ℝ)^j*Z) = r*((-1:ℝ)^(j+1)*Pval) := by
    rw [mul_left_comm,eq,pow_succ]
    ring
  exact pos_of_mul_pos_right (F ▸ mul_pos Cp sign) rp.le

private theorem fast_probe_amplitude {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a r)
    (hWidth : (logScale a r)^2 ≤ (81/16)*(N:ℝ)) :
    ‖meanAmplitude a r (shape N) (positiveFrequency (logScale a r) 0)-1‖ ≤ 1/5 := by
  let H := logScale a r
  obtain ⟨rsmall,h8⟩ := near_origin_size hN ha.le hr hH
  change 8 ≤ H at h8
  have h := first_frequency_width hN (H := H) (H' := H) (by linarith) hWidth (by linarith) (by linarith)
  exact meanAmplitude_first_close hN (by linarith) hr.le rsmall
    (by simpa only [positiveFrequency_re] using h8) h

private theorem norm_minus_one_bound {z : ℂ} (h : ‖z-1‖ ≤ 1/5) : ‖z‖ ≤ 6/5 := by
  have g := norm_add_le (z-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at g
  linarith

private theorem first_even_amplitude {A B ρ : ℂ}
    (hA : ‖A-1‖ ≤ 1/5) (hB : ‖B-1‖ ≤ 1/5)
    (ρn : ‖ρ‖ ≤ 1) (ρr : (63/100:ℝ) ≤ (1+ρ).re) :
    1/5 ≤ (A+ρ*B).re ∧ ‖A+ρ*B‖ ≤ 3 := by
  have up := mul_le_mul ρn (norm_minus_one_bound hB) (norm_nonneg _) zero_le_one
  have e : (A+ρ*B) = (1+ρ)+((A-1)+ρ*(B-1)) := by ring
  have F : ‖(A-1)+ρ*(B-1)‖ ≤ 2/5 := calc
    _ ≤ ‖A-1‖+‖ρ‖*‖B-1‖ := by simpa only [norm_mul] using norm_add_le (A-1) (ρ*(B-1))
    _ ≤ _ := by linarith [mul_le_mul ρn hB (norm_nonneg _) zero_le_one]
  refine ⟨?_,?_⟩
  · rw [e,add_re]
    linarith [(abs_le.mp ((abs_re_le_norm _).trans F)).1]
  · have E := norm_add_le A (ρ*B)
    rw [norm_mul] at E
    linarith [norm_minus_one_bound hA]

private theorem slow_amplitude_small {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 2 < a) (hr : 0 < r)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a r) (k : ℕ) :
    let H := logScale a r
    let H' := logScale a⁻¹ r
    ‖slowRatio (shape N) (Real.log a) H H' k*
      meanAmplitude a⁻¹ r (shape N) (positiveFrequency H' k)‖ ≤ 1/50 := by
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  have ap : 0 < a := by linarith
  have a1 : 1 < a := by linarith
  obtain ⟨rsmall, H8⟩ := near_origin_size hN a1.le hr hH
  obtain ⟨low,high⟩ := logScale_reciprocal_difference a1 hr
  change 8 ≤ H at H8
  change 0 ≤ H'-H at low
  change H'-H ≤ _ at high
  have slow := meanAmplitude_reciprocal_bound hN a1.le hr.le rsmall
    (W := positiveFrequency H' k) (by rw [positiveFrequency_re]; linarith)
  have p := slowRatio_norm_le (show 0 ≤ M by dsimp [M,shape]; positivity)
    (Real.log_nonneg a1.le) (show 0 < H by linarith) (show H ≤ H' by linarith) high k
  have e : Real.exp (-(M*Real.log a))*Real.sqrt a = (a⁻¹)^N := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ap,← Real.exp_add,
      show -(M*Real.log a)+Real.log a*(1/2) = (N:ℝ)*(-Real.log a) by dsimp [M,shape]; ring,
      Real.exp_nat_mul,Real.exp_neg,Real.exp_log ap]
  have i : 0 ≤ a⁻¹ := inv_nonneg.mpr ap.le
  have j : a⁻¹ ≤ (1/2:ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ha.le
  have K : (a⁻¹)^N ≤ (1/2:ℝ)^10 := calc
    _ ≤ (1/2:ℝ)^N := pow_le_pow_left₀ i j _
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  change ‖slowRatio M (Real.log a) H H' k*meanAmplitude a⁻¹ r M (positiveFrequency H' k)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ Real.exp (-(M*Real.log a))*(12*Real.sqrt a) :=
      mul_le_mul p slow (norm_nonneg _) (Real.exp_pos _).le
    _ = 12*(a⁻¹)^N := by rw [mul_left_comm, e]
    _ ≤ _ := by linarith

/-- Uniform near-origin sign when the fast branch dominates. -/
theorem fourier_probe_sign_large_a {N j : ℕ} (hN : 400 ≤ N) (hl : cut N < j) (hj : j ≤ N)
    {a : ℝ} (ha : 1 < a) (h2 : 2 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  let r := probe N a ha j
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  let A (k : ℕ) := meanAmplitude a r M (positiveFrequency H k)
  let B (k : ℕ) := meanAmplitude a⁻¹ r M (positiveFrequency H' k)
  let ρ (k : ℕ) := slowRatio M (Real.log a) H H' k
  have rp : 0 < r := probe_pos N j ha
  obtain ⟨rsmall,H8⟩ := near_origin_size hN ha.le rp hH
  change 8 ≤ H at H8
  have wh := window_after_cut hN hl hj ha (show 0 ≤ H by linarith)
  have h1 : ‖A 0-1‖ ≤ 1/5 := fast_probe_amplitude hN ha rp hH wh
  have S (k : ℕ) : ‖(-1:ℂ)^N*ρ k*B k‖ ≤ 1/50 := by
    rw [mul_assoc,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact slow_amplitude_small hN h2 rp hH k
  apply mode_criterion hN hl hj ha hH (ε := 1) (by norm_num)
  · change 1/5 ≤ (A 0+(-1:ℂ)^N*ρ 0*B 0).re
    have a : |(A 0).re-1| ≤ 1/5 := by simpa only [sub_re,one_re] using (abs_re_le_norm (A 0-1)).trans h1
    have b := (abs_le.mp ((abs_re_le_norm _).trans (S 0))).1
    rw [add_re]
    linarith [(abs_le.mp a).1,b]
  · change ‖A 0+(-1:ℂ)^N*ρ 0*B 0‖ ≤ 3*1
    linarith [norm_add_le (A 0) ((-1:ℂ)^N*ρ 0*B 0),norm_minus_one_bound h1,S 0]
  · dsimp only
    intro k
    change ‖A (k+1)+(-1:ℂ)^N*ρ (k+1)*B (k+1)‖ ≤ 32*1
    have C : ‖A (k+1)‖ ≤ 16 := meanAmplitude_le_sixteen hN (by linarith) rp.le rsmall
      (by simpa only [positiveFrequency_re] using H8)
    linarith [norm_add_le (A (k+1)) ((-1:ℂ)^N*ρ (k+1)*B (k+1)),S (k+1)]

/-- Uniform near-origin sign in every even order. -/
theorem fourier_probe_sign_even {N j : ℕ} (hN : 400 ≤ N) (hl : cut N < j) (hj : j ≤ N)
    (parity : Even N) {a : ℝ} (ha : 1 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  by_cases h2 : 2 < a
  · exact fourier_probe_sign_large_a hN hl hj ha h2 hH
  let r := probe N a ha j
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  let A (k : ℕ) := meanAmplitude a r M (positiveFrequency H k)
  let B (k : ℕ) := meanAmplitude a⁻¹ r M (positiveFrequency H' k)
  let ρ (k : ℕ) := slowRatio M (Real.log a) H H' k
  have ap : 0 < a := by linarith
  have inv : 1/2 ≤ a⁻¹ := by rw [one_div]; exact inv_anti₀ ap (le_of_not_gt h2)
  have rp : 0 < r := probe_pos N j ha
  obtain ⟨rsmall,H8⟩ := near_origin_size hN ha.le rp hH
  obtain ⟨low,high⟩ := logScale_reciprocal_difference ha rp
  change 8 ≤ H at H8
  change 0 ≤ H'-H at low
  change H'-H ≤ _ at high
  have H8' : 8 ≤ H' := by linarith
  have wh := window_after_cut hN hl hj ha (show 0 ≤ H by linarith)
  change H^2 ≤ (81/16)*(N:ℝ) at wh
  have aLog : Real.log a ≤ 1 := by linarith [Real.log_le_sub_one_of_pos ap]
  have hb := first_frequency_width hN (H := H) (H' := H') (by linarith) wh (by linarith) (by linarith)
  have h1 : ‖A 0-1‖ ≤ 1/5 := fast_probe_amplitude hN ha rp hH wh
  have h1' : ‖B 0-1‖ ≤ 1/5 := meanAmplitude_first_close hN inv rp.le rsmall
    (by simpa only [positiveFrequency_re] using H8') hb
  have mp : 0 ≤ M := by dsimp [M,shape]; positivity
  have lp := Real.log_nonneg ha.le
  have S (k : ℕ) : ‖ρ k‖ ≤ 1 :=
    (slowRatio_norm_le mp lp (by linarith) (by linarith) high k).trans
      (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg mp lp]))
  have re := one_add_slowRatio_re mp lp H8 (show H ≤ H' by linarith) high 0
  have head := first_even_amplitude h1 h1' (S 0) re
  have E (k : ℕ) : combinedAmplitude N a r k = A k+ρ k*B k := by
    simp only [combinedAmplitude, parity.neg_one_pow, one_mul]
    rfl
  apply mode_criterion hN hl hj ha hH (ε := 1) (by norm_num)
  · change 1/5 ≤ (combinedAmplitude N a r 0).re
    rw [E]
    exact head.1
  · change ‖combinedAmplitude N a r 0‖ ≤ 3*1
    rw [E,mul_one]
    exact head.2
  · dsimp only
    intro k
    change ‖combinedAmplitude N a r (k+1)‖ ≤ 32*1
    rw [E]
    have C : ‖A (k+1)‖ ≤ 16 := meanAmplitude_le_sixteen hN (by linarith) rp.le rsmall
      (by simpa only [positiveFrequency_re] using H8)
    have D : ‖B (k+1)‖ ≤ 16 := meanAmplitude_le_sixteen hN inv rp.le rsmall
      (by simpa only [positiveFrequency_re] using H8')
    have T := norm_add_le (A (k+1)) (ρ (k+1)*B (k+1))
    rw [norm_mul] at T
    linarith [mul_le_mul (S (k+1)) D (norm_nonneg _) zero_le_one]

end GLZ.WaveNodes
