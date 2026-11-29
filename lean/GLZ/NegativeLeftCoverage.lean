module

public import GLZ.NegativeProbePhase
public import GLZ.NegativeFourierPrefix
public import GLZ.BetaLeftSign

/-! Combine the initial, Fourier, and common Beta windows. Once the
variation certificate is supplied, only nonnegative clock probes remain. -/

@[expose] public section

namespace GLZ.NegativeClock

open Set MeasureTheory GLZ.WaveNodes

theorem negative_probe_sign_of_clock_neg {N j : ℕ} (hN : 400 ≤ N)
    (hj : 1 ≤ j) (hjN : j ≤ N) {a : ℝ} (ha : 1 < a)
    (hc : clock a (probe N a ha j) < 0)
    (hV : ∀ g ∈ Icc (0:ℝ) (71/100),
      IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
        (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j)) := by
  by_cases h : j ≤ cut N
  · exact GLZ.FirstProbe.first_probe_sign hN hj h ha
  have hl := lt_of_not_ge h
  let r := probe N a ha j
  have rp : 0 < r := probe_pos N j ha
  have ap : 0 < a := zero_lt_one.trans ha
  rcases le_total (-clock a r) (Real.log (16*(N:ℝ))) with H | H
  · obtain ⟨V,B⟩ := hV (betaParameter a r) (leftBetaParameter_mem ha rp hc.le)
    exact leftBeta_probe_sign_of_variation hN ha rp hc H (phase_probe_arctan hl hjN ha hc) V B
  · apply fourier_probe_sign hN hl hjN ha
    change Real.log (16*(N:ℝ)) ≤ logScale a r
    unfold clock at H
    unfold logScale
    linarith only [H,(correction_bounds ap rp.le).1]

theorem negative_roots_of_nonneg_clock_probe_signs {N : ℕ} (hN : 400 ≤ N) {a : ℝ}
    (ha : 1 < a)
    (hV : ∀ g ∈ Icc (0:ℝ) (71/100),
      IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
        (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4)
    (hs : ∀ j : ℕ, cut N < j → j ≤ N → 0 ≤ clock a (probe N a ha j) →
      0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j))) :
    ∃ root : Fin (N-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N (a/(a-1)^2)).eval (root j) = 0 := by
  apply negative_roots_of_probe_signs hN ha
  intro j hj hjN
  by_cases h : j ≤ cut N
  · exact GLZ.FirstProbe.first_probe_sign hN hj h ha
  rcases lt_or_ge (clock a (probe N a ha j)) 0 with hc | hc
  · exact negative_probe_sign_of_clock_neg hN hj hjN ha hc hV
  · exact hs j (lt_of_not_ge h) hjN hc

end GLZ.NegativeClock
