module

public import GLZ.BetaIntervalVertex
public import GLZ.BetaDensitySineFormula
public import GLZ.BetaDensityTail

/-! Rational intervals enclose the density and its derivative on each
rectangular cell. Each accumulated bound is rounded upward to a dyadic. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set MeasureTheory GLZ.RationalIntervals

def slopeInterval (G Z : Interval) : Interval :=
  ((point 2).mul Z).sub (G.mul (gapInterval Z))

def magnitudeInterval (left : Bool) (G Z : Interval) : Interval :=
  if left then (slopeInterval G Z).neg else slopeInterval G Z

private theorem slopeInterval_contains {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) :
    (slopeInterval G Z).Contains (sineBetaSlope g z) := by
  unfold slopeInterval sineBetaSlope sineBetaGap
  simpa only [Rat.cast_ofNat] using
    sub_contains (mul_contains (point_contains 2) hz) (mul_contains hg (gapInterval_contains hz))

private theorem magnitudeInterval_contains {left : Bool} {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) (p : 0 < (magnitudeInterval left G Z).lower) :
    (magnitudeInterval left G Z).Contains |sineBetaSlope g z| := by
  have h := slopeInterval_contains hg hz
  have q : (0:ℝ) < ((magnitudeInterval left G Z).lower:ℝ) := Rat.cast_pos.mpr p
  cases left
  · have U : 0 < sineBetaSlope g z := q.trans_le h.1
    simpa [magnitudeInterval,abs_of_pos U] using h
  · have N := neg_contains h
    have U : 0 < -sineBetaSlope g z := q.trans_le N.1
    simpa only [magnitudeInterval,ite_true,abs_of_neg (neg_pos.mp U)] using N

def cubeInterval (A : Interval) : Interval := (A.mul A).mul A

private theorem cubeInterval_contains {A : Interval} {x : ℝ} (h : A.Contains x) :
    (cubeInterval A).Contains (x^3) := by
  simpa only [cubeInterval,pow_succ,pow_zero,one_mul] using mul_contains (mul_contains h h) h

def sineDensityInterval (left : Bool) (G Z : Interval) : Interval :=
  ((gapInterval Z).sqrt 48).div (magnitudeInterval left G Z)

theorem sineDensityInterval_contains {left : Bool} {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) (hgap : 0 ≤ (gapInterval Z).lower)
    (hp : 0 < (magnitudeInterval left G Z).lower) :
    (sineDensityInterval left G Z).Contains (sineBetaDensity g z) :=
  div_contains (sqrt_contains (gapInterval_contains hz) hgap 48) (magnitudeInterval_contains hg hz hp) hp

def sineDecayInterval (left : Bool) (G Z : Interval) : Interval :=
  let U := gapInterval Z
  (((point 2).add ((G.mul Z).mul U)).mul (U.sqrt 48)).div (cubeInterval (magnitudeInterval left G Z))

theorem sineDecayInterval_contains {left : Bool} {G Z : Interval} {g z : ℝ}
    (hg : G.Contains g) (hz : Z.Contains z) (hgap : 0 ≤ (gapInterval Z).lower)
    (hp : 0 < (magnitudeInterval left G Z).lower)
    (hcube : 0 < (cubeInterval (magnitudeInterval left G Z)).lower) :
    (sineDecayInterval left G Z).Contains (sineBetaDecay g z) := by
  have U : (gapInterval Z).Contains (sineBetaGap z) := gapInterval_contains hz
  unfold sineDecayInterval sineBetaDecay
  simpa only [Rat.cast_ofNat] using
    div_contains (mul_contains (add_contains (point_contains 2) (mul_contains (mul_contains hg hz) U))
      (sqrt_contains U hgap 48)) (cubeInterval_contains (magnitudeInterval_contains hg hz hp)) hcube

def normalizerGapInterval (G : Interval) : Interval := gapInterval (stationaryInterval G)

def normalizerScaleInterval (G : Interval) : Interval :=
  ((G.mul G).add ((point 2).div (normalizerGapInterval G))).div (point 2)

def betaNormalizerInterval (G : Interval) : Interval :=
  ((normalizerScaleInterval G).sqrt 48).mul ((normalizerGapInterval G).sqrt 48)

private theorem betaNormalizerInterval_contains {G : Interval} {g : ℝ} (h : G.Contains g)
    (hG : 0 ≤ G.lower) (hU : 0 < (normalizerGapInterval G).lower)
    (hM : 0 ≤ (normalizerScaleInterval G).lower) :
    (betaNormalizerInterval G).Contains (betaDensityLeading g)⁻¹ := by
  have U : (normalizerGapInterval G).Contains (sineBetaGap (betaStationary g)) :=
    gapInterval_contains (stationaryInterval_contains h hG)
  have I : (normalizerScaleInterval G).Contains ((g^2+2/sineBetaGap (betaStationary g))/2) := by
    unfold normalizerScaleInterval
    simpa only [Rat.cast_ofNat,pow_two] using
      div_contains (add_contains (mul_contains h h) (div_contains (point_contains 2) U hU))
        (point_contains 2) (by norm_num [point] : 0 < (point 2).lower)
  rw [betaDensityLeading_inv_sine]
  exact mul_contains (sqrt_contains I hM 48) (sqrt_contains U hU.le 48)

def referenceDenominator (T : Interval) : Interval := ((point 2).mul T).mul (T.sqrt 48)

def betaErrorSlopeInterval (G T L R : Interval) : Interval :=
  (referenceDenominator T).inv.sub
    (((sineDecayInterval true G L).add (sineDecayInterval false G R)).mul (betaNormalizerInterval G))

def BetaCellValid (G T L R : Interval) : Prop :=
  0 ≤ G.lower ∧
  0 < (normalizerGapInterval G).lower ∧ 0 ≤ (normalizerScaleInterval G).lower ∧
  0 ≤ T.lower ∧ 0 < (referenceDenominator T).lower ∧
  0 ≤ (gapInterval L).lower ∧ 0 ≤ (gapInterval R).lower ∧
  0 < (magnitudeInterval true G L).lower ∧ 0 < (magnitudeInterval false G R).lower ∧
  0 < (cubeInterval (magnitudeInterval true G L)).lower ∧
  0 < (cubeInterval (magnitudeInterval false G R)).lower

instance (G T L R : Interval) : Decidable (BetaCellValid G T L R) := by
  unfold BetaCellValid
  infer_instance

def betaCellUpper (G T L R : Interval) : ℚ := dyadicUpper 36 (betaErrorSlopeInterval G T L R).absUpper

theorem betaCellUpper_sound {G T L R : Interval} {g t : ℝ}
    (h : BetaCellValid G T L R) (hg : |g| ≤ 1) (ht : 0 < t)
    (gI : G.Contains g) (tI : T.Contains t)
    (lI : L.Contains (realBetaLeft g t)) (rI : R.Contains (realBetaRight g t)) :
    |normalizedBetaErrorSlope g t| ≤ (betaCellUpper G T L R:ℝ) := by
  obtain ⟨hG,hU,hM,hT,hD,hL,hR,lP,rP,lC,rC⟩ := h
  have n := betaNormalizerInterval_contains gI hG hU hM
  have d : (referenceDenominator T).Contains (2*t*Real.sqrt t) := by
    unfold referenceDenominator
    simpa only [Rat.cast_ofNat] using mul_contains (mul_contains (point_contains 2) tI) (sqrt_contains tI hT 48)
  have f := inv_contains d hD
  have l := sineDecayInterval_contains gI lI hL lP lC
  have r := sineDecayInterval_contains gI rI hR rP rC
  have H := sub_contains f (mul_contains (add_contains l r) n)
  rw [← (realBetaDensity_sine_formula hg ht).2] at H
  have e : (2*t*Real.sqrt t)⁻¹-(-deriv (realBetaDensity g) t)*(betaDensityLeading g)⁻¹ =
      normalizedBetaErrorSlope g t := by unfold normalizedBetaErrorSlope; ring
  rw [e] at H
  exact (abs_le_absUpper H).trans ((Rat.cast_le (K := ℝ)).mpr (le_dyadicUpper _ _))

def BetaTailValid (G L R : Interval) : Prop :=
  0 ≤ G.lower ∧ 0 < (normalizerGapInterval G).lower ∧ 0 ≤ (normalizerScaleInterval G).lower ∧
  0 ≤ (gapInterval L).lower ∧ 0 ≤ (gapInterval R).lower ∧
  0 < (magnitudeInterval true G L).lower ∧ 0 < (magnitudeInterval false G R).lower

instance (G L R : Interval) : Decidable (BetaTailValid G L R) := by
  unfold BetaTailValid
  infer_instance

def betaTailInterval (G L R : Interval) : Interval :=
  ((((sineDensityInterval true G L).add (sineDensityInterval false G R)).mul
    (betaNormalizerInterval G)).add (((point 2).sqrt 48).inv))

def betaTailUpper (G L R : Interval) : ℚ := dyadicUpper 36 (betaTailInterval G L R).upper

theorem betaTailUpper_sound {G L R : Interval} {g : ℝ} (hg : |g| ≤ 1)
    (h : BetaTailValid G L R) (gI : G.Contains g)
    (lI : L.Contains (realBetaLeft g 2)) (rI : R.Contains (realBetaRight g 2)) :
    (∫ t in Ioi 2, |normalizedBetaErrorSlope g t|) ≤ (betaTailUpper G L R:ℝ) := by
  obtain ⟨hG,hU,hM,hL,hR,hp,hq⟩ := h
  have n := betaNormalizerInterval_contains gI hG hU hM
  have l := sineDensityInterval_contains gI lI hL hp
  have r := sineDensityInterval_contains gI rI hR hq
  have S : (((point 2).sqrt 48).inv).Contains (Real.sqrt 2)⁻¹ := by
    have D := inv_contains (sqrt_contains (point_contains 2) (by norm_num [point]) 48)
      (by decide +kernel : 0 < ((point 2).sqrt 48).lower)
    simpa only [Rat.cast_ofNat] using D
  have K := add_contains (mul_contains (add_contains l r) n) S
  rw [← (realBetaDensity_sine_formula hg (by norm_num : (0:ℝ) < 2)).1,← div_eq_mul_inv] at K
  exact ((normalizedBetaErrorSlope_tail hg (by norm_num : (0:ℝ) < 2)).2.trans K.2).trans
    ((Rat.cast_le (K := ℝ)).mpr (le_dyadicUpper _ _))

end GLZ.WaveNodes
