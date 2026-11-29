module

public import GLZ.BetaIntervalVertex

/-! Integer checks for the stationary point and the two inverse branch
brackets. All four exponential comparisons share fixed denominators. -/

@[expose] public section

namespace GLZ.WaveNodes.BetaInteger

open GLZ.RationalIntervals Set

def parameterDen : ℤ := 10000
def timeDen : ℤ := 2^34
def rootDen : ℤ := 2^42
def stationDen : ℤ := 2^48
def expDen : ℤ := parameterDen*stationDen

structure StationWindow where
  lower : ℤ
  upper : ℤ

structure VertexTicks where
  leftLower : ℤ
  leftUpper : ℤ
  rightLower : ℤ
  rightUpper : ℤ

def parameter (g : ℤ) : ℚ := (g:ℚ)/parameterDen
def timeValue (t : ℤ) : ℚ := (t:ℚ)/timeDen
def rootValue (z : ℤ) : ℚ := (z:ℚ)/rootDen

noncomputable def stationValue (s : ℤ) : ℝ := (s:ℝ)/stationDen

def VertexTicks.asVertex (v : VertexTicks) : BetaVertex :=
  ⟨⟨rootValue v.leftLower,rootValue v.leftUpper⟩,
    ⟨rootValue v.rightLower,rootValue v.rightUpper⟩⟩

def stationaryNumerator (g s : ℤ) : ℤ :=
  2*s*parameterDen*stationDen-g*(stationDen^2-s^2)

def StationWindow.Valid (S : StationWindow) (g : ℤ) : Prop :=
  0 ≤ g ∧ g ≤ parameterDen ∧ 0 ≤ S.lower ∧ S.lower ≤ S.upper ∧
    stationaryNumerator g S.lower ≤ 0 ∧ 0 ≤ stationaryNumerator g S.upper

instance (S : StationWindow) (g : ℤ) : Decidable (S.Valid g) := by
  unfold StationWindow.Valid
  infer_instance

private theorem parameter_mem {g : ℤ} (lo : 0 ≤ g) (hi : g ≤ parameterDen) :
    (parameter g:ℝ) ∈ Icc (0:ℝ) 1 := by
  have L : 0 ≤ (g:ℝ) := by exact_mod_cast lo
  have U : (g:ℝ) ≤ 10000 := by exact_mod_cast hi
  unfold parameter parameterDen
  push_cast
  constructor <;> linarith only [L,U]

theorem StationWindow.sound {S : StationWindow} {g : ℤ} (h : S.Valid g) :
    stationValue S.lower ≤ betaStationary (parameter g) ∧
      betaStationary (parameter g) ≤ stationValue S.upper := by
  obtain ⟨g₀,g₁,s₀,ss,l,u⟩ := h
  let p := (parameter g:ℝ)
  let s := betaStationary p
  let f (x : ℝ) := 2*x-p*(1-x^2)
  have P := (parameter_mem g₀ g₁).1
  have L : 0 ≤ stationValue S.lower := by
    unfold stationValue stationDen
    have z : 0 ≤ (S.lower:ℝ) := by exact_mod_cast s₀
    positivity
  have U : 0 ≤ stationValue S.upper := by
    unfold stationValue stationDen
    have z : 0 ≤ (S.upper:ℝ) := by exact_mod_cast s₀.trans ss
    positivity
  have sP : 0 ≤ s := by
    unfold s betaStationary
    exact div_nonneg P (by positivity)
  have sE : f s = 0 := by
    have h := (betaStationary_spec p).2.1
    change p*(1-s^2) = 2*s at h
    exact sub_eq_zero.mpr h.symm
  have sign (k : ℤ) :
      (stationaryNumerator g k:ℝ) = ((parameterDen:ℝ)*(stationDen:ℝ)^2)*f (stationValue k) := by
    unfold stationaryNumerator f p parameter stationValue stationDen parameterDen
    push_cast
    ring
  have C : 0 < (parameterDen:ℝ)*(stationDen:ℝ)^2 := by norm_num [parameterDen,stationDen]
  have l₀ : f (stationValue S.lower) ≤ 0 := by
    have a : (stationaryNumerator g S.lower:ℝ) ≤ 0 := by exact_mod_cast l
    rw [sign] at a
    exact nonpos_of_mul_nonpos_right a C
  have u₀ : 0 ≤ f (stationValue S.upper) := by
    have a : 0 ≤ (stationaryNumerator g S.upper:ℝ) := by exact_mod_cast u
    rw [sign] at a
    exact nonneg_of_mul_nonneg_right a C
  have mono : StrictMonoOn f (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    have z : 0 ≤ x+y := add_nonneg hx hy
    have v : 0 < (y-x)*(2+p*(x+y)) :=
      mul_pos (sub_pos.mpr hxy) (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg P z))
    unfold f
    nlinarith only [v]
  rw [← sE] at l₀ u₀
  exact ⟨(mono.le_iff_le L sP).mp l₀,(mono.le_iff_le sP U).mp u₀⟩

def clockNumerator (g t z s : ℤ) : ℤ :=
  parameterDen*(2^14)*t+g*((2^6)*z-s)

private theorem clockNumerator_eq (g t z s : ℤ) :
    (clockNumerator g t z s:ℝ)/expDen =
      (timeValue t:ℝ)+(parameter g:ℝ)*((rootValue z:ℝ)-stationValue s) := by
  unfold clockNumerator expDen timeValue parameter rootValue stationValue timeDen rootDen stationDen parameterDen
  norm_num only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Rat.cast_div,
    Rat.cast_intCast]
  ring

def below (g t z l u : ℤ) : Prop :=
  let a := clockNumerator g t z l
  |a| ≤ 3*expDen ∧ expIntegerUpper a expDen*(rootDen^2-z^2)*stationDen^2 ≤
    (stationDen^2-u^2)*rootDen^2*ticks^4

def above (g t z l u : ℤ) : Prop :=
  let a := clockNumerator g t z u
  |a| ≤ 3*expDen ∧ (stationDen^2-l^2)*rootDen^2*ticks^4 ≤
    expIntegerLower a expDen*(rootDen^2-z^2)*stationDen^2

instance (g t z l u : ℤ) : Decidable (below g t z l u) := by unfold below; infer_instance
instance (g t z l u : ℤ) : Decidable (above g t z l u) := by unfold above; infer_instance

private theorem compare_ticks {e z s : ℤ} (h :
    e*(rootDen^2-z^2)*stationDen^2 ≤ (stationDen^2-s^2)*rootDen^2*ticks^4) :
    ((e:ℝ)/(ticks:ℝ)^4)*(1-(rootValue z:ℝ)^2) ≤ 1-stationValue s^2 := by
  have D : 0 < (ticks:ℝ)^4*(rootDen:ℝ)^2*(stationDen:ℝ)^2 := by norm_num [ticks,rootDen,stationDen]
  apply (mul_le_mul_iff_of_pos_right D).mp
  have H : (↑(e*(rootDen^2-z^2)*stationDen^2):ℝ) ≤
      (↑((stationDen^2-s^2)*rootDen^2*ticks^4):ℝ) := by exact_mod_cast h
  unfold rootValue stationValue
  push_cast at H ⊢
  norm_num [ticks,rootDen,stationDen] at H ⊢
  nlinarith only [H]

private theorem compare_ticks_rev {e z s : ℤ} (h :
    (stationDen^2-s^2)*rootDen^2*ticks^4 ≤ e*(rootDen^2-z^2)*stationDen^2) :
    1-stationValue s^2 ≤ ((e:ℝ)/(ticks:ℝ)^4)*(1-(rootValue z:ℝ)^2) := by
  have D : 0 < (ticks:ℝ)^4*(rootDen:ℝ)^2*(stationDen:ℝ)^2 := by norm_num [ticks,rootDen,stationDen]
  apply (mul_le_mul_iff_of_pos_right D).mp
  have H : (↑((stationDen^2-s^2)*rootDen^2*ticks^4):ℝ) ≤
      (↑(e*(rootDen^2-z^2)*stationDen^2):ℝ) := by exact_mod_cast h
  unfold rootValue stationValue
  push_cast at H ⊢
  norm_num [ticks,rootDen,stationDen] at H ⊢
  nlinarith only [H]

private theorem expDen_pos : 0 < expDen := by decide

private theorem below_sound {S : StationWindow} {g t z : ℤ} (hS : S.Valid g)
    (hz : (rootValue z:ℝ)^2 < 1) (h : below g t z S.lower S.upper) :
    (timeValue t:ℝ) ≤ realBetaTime (parameter g) (rootValue z) := by
  obtain ⟨l,u⟩ := StationWindow.sound hS
  have P := (parameter_mem hS.1 hS.2.1).1
  have s₀ : 0 ≤ betaStationary (parameter g) := by
    unfold betaStationary
    exact div_nonneg P (by positivity)
  let a := clockNumerator g t z S.lower
  have E := (expIntegerBounds expDen_pos h.1).2
  change Real.exp ((a:ℝ)/expDen) ≤ _ at E
  unfold a at E
  rw [clockNumerator_eq] at E
  apply (vertexClock_le_iff hz).mpr
  calc
    _ ≤ ((expIntegerUpper a expDen:ℝ)/(ticks:ℝ)^4)*(1-(rootValue z:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hz.le)
      exact (Real.exp_le_exp.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left l _) P) _)).trans E
    _ ≤ 1-stationValue S.upper^2 := compare_ticks h.2
    _ ≤ _ := sub_le_sub_left (pow_le_pow_left₀ s₀ u 2) _

private theorem above_sound {S : StationWindow} {g t z : ℤ} (hS : S.Valid g)
    (hz : (rootValue z:ℝ)^2 < 1) (h : above g t z S.lower S.upper) :
    realBetaTime (parameter g) (rootValue z) ≤ (timeValue t:ℝ) := by
  obtain ⟨l,u⟩ := StationWindow.sound hS
  have P := (parameter_mem hS.1 hS.2.1).1
  have L : 0 ≤ stationValue S.lower := by
    have q : 0 ≤ (S.lower:ℝ) := by exact_mod_cast hS.2.2.1
    unfold stationValue stationDen
    positivity
  let a := clockNumerator g t z S.upper
  have E := (expIntegerBounds expDen_pos h.1).1
  change _ ≤ Real.exp ((a:ℝ)/expDen) at E
  unfold a at E
  rw [clockNumerator_eq] at E
  apply (vertexClock_ge_iff hz).mpr
  calc
    _ ≤ 1-stationValue S.lower^2 := sub_le_sub_left (pow_le_pow_left₀ L l 2) _
    _ ≤ ((expIntegerLower a expDen:ℝ)/(ticks:ℝ)^4)*(1-(rootValue z:ℝ)^2) := compare_ticks_rev h.2
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hz.le)
      exact E.trans (Real.exp_le_exp.mpr (add_le_add_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left u _) P) _))

def VertexTicks.Valid (v : VertexTicks) (S : StationWindow) (g t : ℤ) : Prop :=
  0 < t ∧
  (-rootDen < v.leftLower ∧ -rootDen < v.leftUpper ∧
    2^6*v.leftLower ≤ S.lower ∧ 2^6*v.leftUpper ≤ S.lower) ∧
  (S.upper ≤ 2^6*v.rightLower ∧ S.upper ≤ 2^6*v.rightUpper ∧
    v.rightLower < rootDen ∧ v.rightUpper < rootDen) ∧
  below g t v.leftLower S.lower S.upper ∧ above g t v.leftUpper S.lower S.upper ∧
  above g t v.rightLower S.lower S.upper ∧ below g t v.rightUpper S.lower S.upper

instance (v : VertexTicks) (S : StationWindow) (g t : ℤ) : Decidable (v.Valid S g t) := by
  unfold VertexTicks.Valid
  infer_instance

theorem VertexTicks.sound {v : VertexTicks} {S : StationWindow} {g t : ℤ}
    (hS : S.Valid g) (hv : v.Valid S g t) :
    0 < (timeValue t:ℝ) ∧
      v.asVertex.left.Contains (realBetaLeft (parameter g) (timeValue t)) ∧
      v.asVertex.right.Contains (realBetaRight (parameter g) (timeValue t)) := by
  obtain ⟨t₀,⟨la,lb,lc,ld⟩,⟨ra,rb,rc,rd⟩,l₁,l₂,r₁,r₂⟩ := hv
  have tp : 0 < (timeValue t:ℝ) := by
    unfold timeValue timeDen
    push_cast
    have h : 0 < (t:ℝ) := by exact_mod_cast t₀
    positivity
  have gp := parameter_mem hS.1 hS.2.1
  have hg : |(parameter g:ℝ)| ≤ 1 := by rw [abs_of_nonneg gp.1]; exact gp.2
  obtain ⟨S₀,S₁⟩ := StationWindow.sound hS
  have sp := abs_lt.mp (betaStationary_abs_lt_one (parameter g:ℝ))
  have L {z : ℤ} (a : -rootDen < z) (b : 2^6*z ≤ S.lower) :
      (rootValue z:ℝ) ∈ Ioc (-1:ℝ) (betaStationary (parameter g)) := by
    have A : -(rootDen:ℝ) < (z:ℝ) := by exact_mod_cast a
    have B : 2^6*(z:ℝ) ≤ (S.lower:ℝ) := by exact_mod_cast b
    refine ⟨?_,?_⟩
    · unfold rootValue rootDen at A ⊢
      push_cast
      norm_num at A
      linarith only [A]
    · apply le_trans _ S₀
      unfold rootValue stationValue rootDen stationDen
      push_cast
      linarith only [B]
  have R {z : ℤ} (a : S.upper ≤ 2^6*z) (b : z < rootDen) :
      (rootValue z:ℝ) ∈ Ico (betaStationary (parameter g)) 1 := by
    have A : (S.upper:ℝ) ≤ 2^6*(z:ℝ) := by exact_mod_cast a
    have B : (z:ℝ) < (rootDen:ℝ) := by exact_mod_cast b
    refine ⟨S₁.trans ?_,?_⟩
    · unfold rootValue stationValue rootDen stationDen
      push_cast
      linarith only [A]
    · unfold rootValue rootDen at B ⊢
      push_cast
      norm_num at B
      linarith only [B]
  have l {z : ℤ} (h : (rootValue z:ℝ) ∈ Ioc (-1:ℝ) (betaStationary (parameter g))) :
      (rootValue z:ℝ)^2 < 1 := by
    have q : |(rootValue z:ℝ)| < |(1:ℝ)| := by
      rw [abs_one]
      exact abs_lt.mpr ⟨h.1,h.2.trans_lt sp.2⟩
    simpa only [one_pow] using sq_lt_sq.mpr q
  have r {z : ℤ} (h : (rootValue z:ℝ) ∈ Ico (betaStationary (parameter g)) 1) :
      (rootValue z:ℝ)^2 < 1 := by
    have q : |(rootValue z:ℝ)| < |(1:ℝ)| := by
      rw [abs_one]
      exact abs_lt.mpr ⟨sp.1.trans_le h.1,h.2⟩
    simpa only [one_pow] using sq_lt_sq.mpr q
  exact ⟨tp,realBetaLeft_vertex hg tp (L la lc) (L lb ld)
    (below_sound hS (l (L la lc)) l₁) (above_sound hS (l (L lb ld)) l₂),
    realBetaRight_vertex hg tp (R ra rc) (R rb rd)
      (above_sound hS (r (R ra rc)) r₁) (below_sound hS (r (R rb rd)) r₂)⟩

end GLZ.WaveNodes.BetaInteger
