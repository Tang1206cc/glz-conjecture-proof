module

public import GLZ.BetaRealBranches
public import GLZ.RationalExpHorner

/-! Rational vertex checks for the two real inverse branches. The
comparison is done on exponentials, so it uses no logarithm oracle. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set GLZ.RationalIntervals

def gapInterval (S : Interval) : Interval := (point 1).sub (S.mul S)

theorem gapInterval_contains {S : Interval} {s : ℝ} (hs : S.Contains s) :
    (gapInterval S).Contains (1-s^2) := by
  unfold gapInterval
  simpa only [Rat.cast_one,pow_two] using sub_contains (point_contains 1) (mul_contains hs hs)

def stationaryDiscriminantInterval (G : Interval) : Interval := (point 1).add (G.mul G)

def stationaryDenominatorInterval (G : Interval) : Interval :=
  (point 1).add ((stationaryDiscriminantInterval G).sqrt 48)

def stationaryInterval (G : Interval) : Interval := G.div (stationaryDenominatorInterval G)

theorem stationaryInterval_contains {G : Interval} {g : ℝ} (h : G.Contains g) (p : 0 ≤ G.lower) :
    (stationaryInterval G).Contains (betaStationary g) := by
  have up : 0 ≤ G.upper := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr p).trans (h.1.trans h.2))
  have mp : 0 ≤ (G.mul G).lower := by
    unfold Interval.mul
    exact le_min (le_min (mul_nonneg p p) (mul_nonneg p up))
      (le_min (mul_nonneg up p) (mul_nonneg up up))
  have lp : 0 ≤ (stationaryDiscriminantInterval G).lower := by
    change 0 ≤ 1+(G.mul G).lower
    exact add_nonneg zero_le_one mp
  have hD : (stationaryDiscriminantInterval G).Contains (1+g^2) := by
    simpa only [stationaryDiscriminantInterval,Rat.cast_one,pow_two] using
      add_contains (point_contains 1) (mul_contains h h)
  have sq := sqrt_contains hD lp 48
  have sd : 0 ≤ ((stationaryDiscriminantInterval G).sqrt 48).lower := by
    unfold Interval.sqrt sqrtPoint
    positivity
  have dp : 0 < (stationaryDenominatorInterval G).lower := by
    change 0 < 1+((stationaryDiscriminantInterval G).sqrt 48).lower
    exact add_pos_of_pos_of_nonneg zero_lt_one sd
  have hd : (stationaryDenominatorInterval G).Contains (1+Real.sqrt (1+g^2)) := by
    simpa only [stationaryDenominatorInterval,Rat.cast_one] using add_contains (point_contains 1) sq
  exact div_contains h hd dp

theorem vertexClock_le_iff {g t z : ℝ} (hz : z^2 < 1) :
    t ≤ realBetaTime g z ↔
      Real.exp (t+g*(z-betaStationary g))*(1-z^2) ≤ 1-(betaStationary g)^2 := by
  have hp := (betaStationary_spec g).1
  rw [Real.exp_add,mul_assoc,mul_comm (Real.exp t),← le_div_iff₀ (Real.exp_pos t),div_eq_mul_inv,
    ← Real.exp_neg,mul_comm (1-betaStationary g^2),← div_le_iff₀ hp,← realBetaTime_exp hz,
    Real.exp_le_exp,neg_le_neg_iff]

theorem vertexClock_ge_iff {g t z : ℝ} (hz : z^2 < 1) :
    realBetaTime g z ≤ t ↔
      1-(betaStationary g)^2 ≤ Real.exp (t+g*(z-betaStationary g))*(1-z^2) := by
  have hp := (betaStationary_spec g).1
  rw [Real.exp_add,mul_assoc,mul_comm (Real.exp t),← div_le_iff₀ (Real.exp_pos t),div_eq_mul_inv,
    ← Real.exp_neg,mul_comm (1-betaStationary g^2),← le_div_iff₀ hp,← realBetaTime_exp hz,
    Real.exp_le_exp,neg_le_neg_iff]

def vertexBelow (S : Interval) (g t z : ℚ) : Prop :=
  let q := t+g*(z-S.lower)
  |q| ≤ 3 ∧ (expHornerBound q).upper*(1-z^2) ≤ 1-S.upper^2

instance (S : Interval) (g t z : ℚ) : Decidable (vertexBelow S g t z) := by unfold vertexBelow; infer_instance

def vertexAbove (S : Interval) (g t z : ℚ) : Prop :=
  let q := t+g*(z-S.upper)
  |q| ≤ 3 ∧ 1-S.lower^2 ≤ (expHornerBound q).lower*(1-z^2)

instance (S : Interval) (g t z : ℚ) : Decidable (vertexAbove S g t z) := by unfold vertexAbove; infer_instance

private theorem vertexBelow_sound {S : Interval} {g t z : ℚ}
    (hs : S.Contains (betaStationary (g:ℝ))) (hS : 0 ≤ S.lower) (hg : 0 ≤ g)
    (hz : (z:ℝ) ∈ Ioo (-1:ℝ) 1) (h : vertexBelow S g t z) :
    (t:ℝ) ≤ realBetaTime (g:ℝ) (z:ℝ) := by
  let q := t+g*(z-S.lower)
  let s := betaStationary (g:ℝ)
  have L : 0 ≤ s := (Rat.cast_nonneg.mpr hS).trans hs.1
  have zp : (z:ℝ)^2 < 1 := by
    have h : |(z:ℝ)| < |(1:ℝ)| := by simpa only [abs_one] using abs_lt.mpr hz
    simpa only [one_pow] using sq_lt_sq.mpr h
  have E : (t:ℝ)+(g:ℝ)*((z:ℝ)-s) ≤ (q:ℝ) := by
    unfold q
    push_cast
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 (z:ℝ)) (Rat.cast_nonneg.mpr hg)
    linarith only [H]
  apply (vertexClock_le_iff zp).mpr
  calc
    _ ≤ ((expHornerBound q).upper:ℝ)*(1-(z:ℝ)^2) :=
      mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr E).trans (expHornerBound_contains h.1).2)
        (sub_nonneg.mpr zp.le)
    _ ≤ 1-(S.upper:ℝ)^2 := by exact_mod_cast h.2
    _ ≤ 1-s^2 := sub_le_sub_left (pow_le_pow_left₀ L hs.2 2) _

private theorem vertexAbove_sound {S : Interval} {g t z : ℚ}
    (hs : S.Contains (betaStationary (g:ℝ))) (hS : 0 ≤ S.lower) (hg : 0 ≤ g)
    (hz : (z:ℝ) ∈ Ioo (-1:ℝ) 1) (h : vertexAbove S g t z) :
    realBetaTime (g:ℝ) (z:ℝ) ≤ (t:ℝ) := by
  let q := t+g*(z-S.upper)
  let s := betaStationary (g:ℝ)
  have zp : (z:ℝ)^2 < 1 := by
    have h : |(z:ℝ)| < |(1:ℝ)| := by simpa only [abs_one] using abs_lt.mpr hz
    simpa only [one_pow] using sq_lt_sq.mpr h
  have E : (q:ℝ) ≤ (t:ℝ)+(g:ℝ)*((z:ℝ)-s) := by
    unfold q
    push_cast
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 (z:ℝ)) (Rat.cast_nonneg.mpr hg)
    linarith only [H]
  apply (vertexClock_ge_iff zp).mpr
  calc
    _ ≤ 1-(S.lower:ℝ)^2 := sub_le_sub_left (pow_le_pow_left₀ (Rat.cast_nonneg.mpr hS) hs.1 2) _
    _ ≤ ((expHornerBound q).lower:ℝ)*(1-(z:ℝ)^2) := by exact_mod_cast h.2
    _ ≤ _ := mul_le_mul_of_nonneg_right ((expHornerBound_contains h.1).1.trans (Real.exp_le_exp.mpr E))
      (sub_nonneg.mpr zp.le)

structure BetaVertex where
  left : Interval
  right : Interval

def BetaVertex.Valid (v : BetaVertex) (g t : ℚ) : Prop :=
  let S := stationaryInterval (point g)
  0 ≤ g ∧ g ≤ 1 ∧ 0 < t ∧ t ≤ 2 ∧
  0 ≤ S.lower ∧
  (-1 < v.left.lower ∧ -1 < v.left.upper ∧ v.left.lower ≤ S.lower ∧ v.left.upper ≤ S.lower) ∧
  (S.upper ≤ v.right.lower ∧ S.upper ≤ v.right.upper ∧ v.right.lower < 1 ∧ v.right.upper < 1) ∧
  vertexBelow S g t v.left.lower ∧ vertexAbove S g t v.left.upper ∧
  vertexAbove S g t v.right.lower ∧ vertexBelow S g t v.right.upper

instance (v : BetaVertex) (g t : ℚ) : Decidable (v.Valid g t) := by unfold BetaVertex.Valid; infer_instance

theorem BetaVertex.sound {v : BetaVertex} {g t : ℚ} (hv : v.Valid g t) :
    v.left.Contains (realBetaLeft (g:ℝ) (t:ℝ)) ∧
      v.right.Contains (realBetaRight (g:ℝ) (t:ℝ)) := by
  let S := stationaryInterval (point g)
  obtain ⟨g₀,g₁,t₀,_,s₀,⟨la,lb,lc,ld⟩,⟨ra,rb,rc,rd⟩,l₁,l₂,r₁,r₂⟩ := hv
  have hp : (0:ℝ) ≤ g := Rat.cast_nonneg.mpr g₀
  have hg : |(g:ℝ)| ≤ 1 := by rw [abs_of_nonneg hp]; exact_mod_cast g₁
  have tp : (0:ℝ) < t := Rat.cast_pos.mpr t₀
  have hs : S.Contains (betaStationary (g:ℝ)) := stationaryInterval_contains (point_contains g) g₀
  have hS : betaStationary (g:ℝ) ∈ Ioo (-1:ℝ) 1 := abs_lt.mp (betaStationary_abs_lt_one _)
  have l {q : ℚ} (qa : -1 < q) (qb : q ≤ S.lower) : (q:ℝ) ∈ Ioc (-1:ℝ) (betaStationary (g:ℝ)) :=
    ⟨by exact_mod_cast qa,((Rat.cast_le (K := ℝ)).mpr qb).trans hs.1⟩
  have r {q : ℚ} (qa : S.upper ≤ q) (qb : q < 1) : (q:ℝ) ∈ Ico (betaStationary (g:ℝ)) 1 :=
    ⟨hs.2.trans ((Rat.cast_le (K := ℝ)).mpr qa),by exact_mod_cast qb⟩
  have lt {q : ℚ} (A : (q:ℝ) ∈ Ioc (-1:ℝ) (betaStationary (g:ℝ))) : (q:ℝ) ∈ Ioo (-1:ℝ) 1 :=
    ⟨A.1,A.2.trans_lt hS.2⟩
  have rt {q : ℚ} (A : (q:ℝ) ∈ Ico (betaStationary (g:ℝ)) 1) : (q:ℝ) ∈ Ioo (-1:ℝ) 1 :=
    ⟨hS.1.trans_le A.1,A.2⟩
  exact ⟨realBetaLeft_vertex hg tp (l la lc) (l lb ld)
    (vertexBelow_sound hs s₀ g₀ (lt (l la lc)) l₁)
    (vertexAbove_sound hs s₀ g₀ (lt (l lb ld)) l₂),
    realBetaRight_vertex hg tp (r ra rc) (r rb rd)
      (vertexAbove_sound hs s₀ g₀ (rt (r ra rc)) r₁)
      (vertexBelow_sound hs s₀ g₀ (rt (r rb rd)) r₂)⟩

end GLZ.WaveNodes
