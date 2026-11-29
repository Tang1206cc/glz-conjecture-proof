module

public import GLZ.BetaMesh
public import GLZ.FixedIntervals

/-! Fixed-point enclosures for the regular part of the real Beta
density. Root brackets and parameter intervals are unchanged. -/

@[expose] public section

namespace GLZ.WaveNodes.BetaFixed

open GLZ.FixedIntervals Set

def gap (Z : Interval) : Interval := (point 1).sub (Z.mul Z)

private theorem gap_contains {Z : Interval} {z : ℝ} (h : Z.Contains z) :
    (gap Z).Contains (sineBetaGap z) := by
  unfold gap sineBetaGap
  simpa only [Int.cast_one,pow_two] using sub_contains (point_contains 1) (mul_contains h h)

def slope (G Z : Interval) : Interval := ((point 2).mul Z).sub (G.mul (gap Z))

private theorem slope_contains {G Z : Interval} {g z : ℝ} (hg : G.Contains g) (hz : Z.Contains z) :
    (slope G Z).Contains (sineBetaSlope g z) := by
  unfold slope sineBetaSlope
  simpa only [Int.cast_ofNat] using sub_contains (mul_contains (point_contains 2) hz)
    (mul_contains hg (gap_contains hz))

def magnitude (left : Bool) (G Z : Interval) : Interval :=
  if left then (slope G Z).neg else slope G Z

private theorem magnitude_contains {left : Bool} {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) (p : 0 < (magnitude left G Z).lower) :
    (magnitude left G Z).Contains |sineBetaSlope g z| := by
  have A := slope_contains hg hz
  have P : 0 < ((magnitude left G Z).lower:ℝ)/(scale:ℝ) :=
    div_pos (by exact_mod_cast p) (by exact_mod_cast scale_pos)
  cases left
  · simp only [magnitude,Bool.false_eq_true,if_false] at P ⊢
    rw [abs_of_pos (P.trans_le A.1)]
    exact A
  · simp only [magnitude,if_true] at P ⊢
    have N := neg_contains A
    rw [abs_of_neg (neg_pos.mp (P.trans_le N.1))]
    exact N

def cube (A : Interval) : Interval := (A.mul A).mul A

def decay (left : Bool) (G Z : Interval) : Interval :=
  let U := gap Z
  (((point 2).add ((G.mul Z).mul U)).mul U.sqrt).div (cube (magnitude left G Z))

private theorem decay_contains {left : Bool} {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) (hgap : 0 ≤ (gap Z).lower)
    (hp : 0 < (magnitude left G Z).lower)
    (hq : 0 < (cube (magnitude left G Z)).lower) :
    (decay left G Z).Contains (sineBetaDecay g z) := by
  have I := gap_contains hz
  have J := magnitude_contains hg hz hp
  unfold decay sineBetaDecay cube at *
  simpa only [Int.cast_ofNat,pow_succ,pow_zero,one_mul] using
    div_contains (mul_contains (add_contains (point_contains 2) (mul_contains (mul_contains hg hz) I))
      (sqrt_contains I hgap)) (mul_contains (mul_contains J J) J) hq

def reference (T : Interval) : Interval := ((point 2).mul T).mul T.sqrt

def errorInterval (S G T L R : Interval) : Interval :=
  (reference T).inv.sub (((decay true G L).add (decay false G R)).mul S)

def CellValid (G T L R : Interval) : Prop :=
  0 ≤ T.lower ∧ 0 < (reference T).lower ∧
  0 ≤ (gap L).lower ∧ 0 ≤ (gap R).lower ∧
  0 < (magnitude true G L).lower ∧ 0 < (magnitude false G R).lower ∧
  0 < (cube (magnitude true G L)).lower ∧ 0 < (cube (magnitude false G R)).lower

instance (G T L R : Interval) : Decidable (CellValid G T L R) := by unfold CellValid; infer_instance

theorem errorInterval_contains {S G T L R : Interval} {g t : ℝ}
    (h : CellValid G T L R) (hg : |g| ≤ 1) (ht : 0 < t)
    (sI : S.Contains (betaDensityLeading g)⁻¹) (gI : G.Contains g) (tI : T.Contains t)
    (lI : L.Contains (realBetaLeft g t)) (rI : R.Contains (realBetaRight g t)) :
    (errorInterval S G T L R).Contains (normalizedBetaErrorSlope g t) := by
  obtain ⟨hT,hD,hL,hR,lP,rP,lC,rC⟩ := h
  have d : (reference T).Contains (2*t*Real.sqrt t) := by
    unfold reference
    simpa only [Int.cast_ofNat] using mul_contains (mul_contains (point_contains 2) tI) (sqrt_contains tI hT)
  have i := inv_contains d hD
  have l := decay_contains gI lI hL lP lC
  have r := decay_contains gI rI hR rP rC
  have H := sub_contains i (mul_contains (add_contains l r) sI)
  rw [← (realBetaDensity_sine_formula hg ht).2] at H
  have e : (2*t*Real.sqrt t)⁻¹-(-deriv (realBetaDensity g) t)*(betaDensityLeading g)⁻¹ =
      normalizedBetaErrorSlope g t := by unfold normalizedBetaErrorSlope; ring
  exact e ▸ H

def NormalizerValid (G : RationalIntervals.Interval) : Prop :=
  0 ≤ G.lower ∧ 0 < (normalizerGapInterval G).lower ∧ 0 ≤ (normalizerScaleInterval G).lower

instance (G : RationalIntervals.Interval) : Decidable (NormalizerValid G) := by
  unfold NormalizerValid
  infer_instance

def normalization (G : RationalIntervals.Interval) : Interval :=
  fromRational (betaNormalizerInterval G)

theorem normalization_contains {G : RationalIntervals.Interval} {g : ℝ}
    (h : NormalizerValid G) (hg : G.Contains g) :
    (normalization G).Contains (betaDensityLeading g)⁻¹ := by
  obtain ⟨hG,hU,hM⟩ := h
  apply fromRational_contains
  have U : (normalizerGapInterval G).Contains (sineBetaGap (betaStationary g)) :=
    gapInterval_contains (stationaryInterval_contains hg hG)
  have I : (normalizerScaleInterval G).Contains ((g^2+2/sineBetaGap (betaStationary g))/2) := by
    unfold normalizerScaleInterval
    simpa only [Rat.cast_ofNat,pow_two] using
      RationalIntervals.div_contains (RationalIntervals.add_contains (RationalIntervals.mul_contains hg hg)
      (RationalIntervals.div_contains (RationalIntervals.point_contains 2) U hU))
      (RationalIntervals.point_contains 2) (by norm_num [RationalIntervals.point] :
        0 < (RationalIntervals.point 2).lower)
  rw [betaDensityLeading_inv_sine]
  exact RationalIntervals.mul_contains (RationalIntervals.sqrt_contains I hM 48)
    (RationalIntervals.sqrt_contains U hU.le 48)

def cellValid (G : Interval) (a b : BetaNode) : Prop :=
  CellValid G (fromRational (timeCell a b)) (fromRational (leftCell a b)) (fromRational (rightCell a b))

instance (G : Interval) (a b : BetaNode) : Decidable (cellValid G a b) := by unfold cellValid; infer_instance

def cellUpper (S G : Interval) (a b : BetaNode) : ℤ :=
  (errorInterval S G (fromRational (timeCell a b))
    (fromRational (leftCell a b)) (fromRational (rightCell a b))).absUpper

theorem cellUpper_sound {S G : Interval} {a b : BetaNode} {g t : ℝ}
    (h : cellValid G a b) (hg : |g| ≤ 1) (ht : 0 < t)
    (sI : S.Contains (betaDensityLeading g)⁻¹) (gI : G.Contains g)
    (tI : (timeCell a b).Contains t) (lI : (leftCell a b).Contains (realBetaLeft g t))
    (rI : (rightCell a b).Contains (realBetaRight g t)) :
    |normalizedBetaErrorSlope g t| ≤ (cellUpper S G a b:ℝ)/(scale:ℝ) :=
  abs_le_absUpper (errorInterval_contains h hg ht sI gI (fromRational_contains tI)
    (fromRational_contains lI) (fromRational_contains rI))

end GLZ.WaveNodes.BetaFixed
