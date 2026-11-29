module

public import GLZ.NegativeLeftCoverage
public import GLZ.BetaRightSign
public import GLZ.BarnesSaddleSign

/-! The right Beta and Barnes signs reduce the large-order negative
root count to the large-modulus probes and the left Beta variation. -/

@[expose] public section

namespace GLZ.NegativeClock

open Set MeasureTheory GLZ.WaveNodes

theorem negative_roots_of_exterior_probe_signs {N : ℕ} (hN : 400 ≤ N) {a : ℝ} (ha : 1 < a)
    (hV : ∀ g ∈ Icc (0:ℝ) (71/100),
      IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
        (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4)
    (hs : ∀ j : ℕ, cut N < j → j ≤ N → 1 ≤ clock a (probe N a ha j) → a/2 ≤ probe N a ha j →
      0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j))) :
    ∃ root : Fin (N-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N (a/(a-1)^2)).eval (root j) = 0 := by
  apply negative_roots_of_nonneg_clock_probe_signs hN ha hV
  intro j hj hjN h
  rcases le_or_gt (clock a (probe N a ha j)) 1 with hc|hc
  · exact negative_probe_sign_rightBeta hN hj hjN ha ⟨h,hc⟩
  · rcases le_or_gt (probe N a ha j) (a/2) with hr|hr
    · exact negative_probe_sign_barnes hN hj hjN ha hc.le hr
    · exact hs j hj hjN hc.le hr.le

end GLZ.NegativeClock
