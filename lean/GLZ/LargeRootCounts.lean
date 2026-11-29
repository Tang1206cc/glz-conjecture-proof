module

public import GLZ.ExteriorProbeSign
public import GLZ.NegativeRightCoverage
public import GLZ.BetaIntegerChecked.All
public import GLZ.PencilRootCounts

/-! The negative and positive candidates exhaust the pencil degree
for every positive parameter at order at least 400. -/

@[expose] public section

namespace GLZ

open GLZ.NegativeClock GLZ.WaveNodes

theorem negative_roots_large_order {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ neg : Fin (N-1) → ℝ, Function.Injective neg ∧
      ∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0 := by
  obtain ⟨a,⟨ha,rfl⟩,_⟩ := parameter hc
  apply negative_roots_of_exterior_probe_signs hN ha
  · exact fun g hg => BetaIntegerChecked.normalizedBetaErrorSlope_variation hg
  · exact fun j hj hjN h r => negative_probe_sign_exterior hN hj hjN ha h r

theorem pencil_complete_root_counts {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    (pencil N c).Splits ∧ (pencil N c).roots.Nodup ∧
      ((pencil N c).roots.toFinset.filter (· < 0)).card = N-1 ∧
      ((pencil N c).roots.toFinset.filter (PositivePhase.turn c < ·)).card = N/2 :=
  pencil_complete_root_counts_of_negative_count hN hc (negative_roots_large_order hN hc)

end GLZ
