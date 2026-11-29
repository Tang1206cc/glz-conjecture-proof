module

public import GLZ.BetaIntervalCell
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! A finite sequence of checked time cells bounds the variation from
its first time through the tail. The endpoint values are checked once
per node and shared by the adjacent cells. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set MeasureTheory GLZ.RationalIntervals

structure BetaNode where
  time : ℚ
  lo : BetaVertex
  hi : BetaVertex

def BetaNode.Valid (a : BetaNode) (G : Interval) : Prop :=
  a.lo.Valid G.lower a.time ∧ a.hi.Valid G.upper a.time

instance (a : BetaNode) (G : Interval) : Decidable (a.Valid G) := by
  unfold BetaNode.Valid
  infer_instance

def timeCell (a b : BetaNode) : Interval := ⟨a.time,b.time⟩

def leftCell (a b : BetaNode) : Interval := ⟨b.lo.left.lower,a.hi.left.upper⟩

def rightCell (a b : BetaNode) : Interval := ⟨a.lo.right.lower,b.hi.right.upper⟩

def betaCellArea (G : Interval) (a b : BetaNode) : ℚ :=
  (b.time-a.time)*betaCellUpper G (timeCell a b) (leftCell a b) (rightCell a b)

def betaMeshValid (G : Interval) (a : BetaNode) : List BetaNode → Prop
  | [] => a.Valid G ∧ a.time = 2 ∧ BetaTailValid G (leftCell a a) (rightCell a a)
  | b::rest => a.Valid G ∧ a.time < b.time ∧
      BetaCellValid G (timeCell a b) (leftCell a b) (rightCell a b) ∧ betaMeshValid G b rest

instance (G : Interval) (a : BetaNode) (cs : List BetaNode) : Decidable (betaMeshValid G a cs) := by
  induction cs generalizing a with
  | nil => unfold betaMeshValid; infer_instance
  | cons b rest IH =>
    letI := IH b
    unfold betaMeshValid
    infer_instance

def betaMeshCheck (G : Interval) (a : BetaNode) : List BetaNode → Bool
  | [] => decide (a.Valid G) && decide (a.time = 2) &&
      decide (BetaTailValid G (leftCell a a) (rightCell a a))
  | b::rest => decide (a.Valid G) && decide (a.time < b.time) &&
      decide (BetaCellValid G (timeCell a b) (leftCell a b) (rightCell a b)) &&
      betaMeshCheck G b rest

theorem betaMeshCheck_eq {G : Interval} {a : BetaNode} {cs : List BetaNode} :
    betaMeshCheck G a cs = true ↔ betaMeshValid G a cs := by
  induction cs generalizing a with
  | nil => simp [betaMeshCheck,betaMeshValid,and_assoc]
  | cons b rest IH => simp [betaMeshCheck,betaMeshValid,IH,and_assoc]

def betaMeshArea (G : Interval) (a : BetaNode) : List BetaNode → ℚ
  | [] => betaTailUpper G (leftCell a a) (rightCell a a)
  | b::rest => betaCellArea G a b+betaMeshArea G b rest

private theorem betaMesh_firstValid {G : Interval} {a : BetaNode} {cs : List BetaNode}
    (h : betaMeshValid G a cs) : a.Valid G := by
  cases cs with
  | nil => exact h.1
  | cons _ _ => exact h.1

private theorem betaNode_time_pos {a : BetaNode} {G : Interval} (h : a.Valid G) :
    0 < (a.time:ℝ) := by
  obtain ⟨_,_,t₀,_⟩ := h.1
  exact Rat.cast_pos.mpr t₀

private theorem cellEncloses {G : Interval} {a b : BetaNode} {g t : ℝ}
    (va : a.Valid G) (vb : b.Valid G) (gI : G.Contains g) (tI : (timeCell a b).Contains t)
    (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    (leftCell a b).Contains (realBetaLeft g t) ∧ (rightCell a b).Contains (realBetaRight g t) := by
  have gCell : g ∈ Icc (G.lower:ℝ) (G.upper:ℝ) := gI
  have tCell : t ∈ Icc (a.time:ℝ) (b.time:ℝ) := tI
  have l := realBetaLeft_cell G₀ gCell G₁ (betaNode_time_pos va) tCell
  have r := realBetaRight_cell G₀ gCell G₁ (betaNode_time_pos va) tCell
  exact ⟨⟨(BetaVertex.sound vb.1).1.1.trans l.1,l.2.trans (BetaVertex.sound va.2).1.2⟩,
    ⟨(BetaVertex.sound va.1).2.1.trans r.1,r.2.trans (BetaVertex.sound vb.2).2.2⟩⟩

private theorem abs_error_measurable (g : ℝ) : Measurable (fun t => |normalizedBetaErrorSlope g t|) := by
  unfold normalizedBetaErrorSlope
  have E : Measurable (fun t : ℝ => 1/(2*t*Real.sqrt t)) := by fun_prop
  exact continuous_abs.measurable.comp (((measurable_deriv (realBetaDensity g)).div_const _).add E)

private theorem betaCellArea_sound {G : Interval} {a b : BetaNode} {g : ℝ}
    (va : a.Valid G) (vb : b.Valid G) (ab : a.time < b.time)
    (c : BetaCellValid G (timeCell a b) (leftCell a b) (rightCell a b))
    (gI : G.Contains g) (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    let S := Ioc (a.time:ℝ) (b.time:ℝ)
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) S ∧
      (∫ t in S, |normalizedBetaErrorSlope g t|) ≤ (betaCellArea G a b:ℝ) := by
  let S := Ioc (a.time:ℝ) (b.time:ℝ)
  let C := (betaCellUpper G (timeCell a b) (leftCell a b) (rightCell a b):ℝ)
  have pos : 0 ≤ g := G₀.trans gI.1
  have hg : |g| ≤ 1 := by rw [abs_of_nonneg pos]; exact gI.2.trans ((le_abs_self _).trans G₁)
  have P (t : ℝ) (ht : t ∈ S) : |normalizedBetaErrorSlope g t| ≤ C := by
    have tI : (timeCell a b).Contains t := ⟨ht.1.le,ht.2⟩
    have K := cellEncloses va vb gI tI G₀ G₁
    exact betaCellUpper_sound c hg ((betaNode_time_pos va).trans ht.1) gI tI K.1 K.2
  have J : IntegrableOn (fun _ : ℝ => C) S :=
    (continuous_const.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have I : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) S :=
    J.mono' (abs_error_measurable g).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        rw [Real.norm_eq_abs,abs_abs]
        exact P t ht)
  refine ⟨I,(setIntegral_mono_on I J measurableSet_Ioc P).trans_eq ?_⟩
  have ab' : (a.time:ℝ) ≤ (b.time:ℝ) := Rat.cast_le.mpr ab.le
  unfold S betaCellArea
  rw [← intervalIntegral.integral_of_le ab',intervalIntegral.integral_const,smul_eq_mul,Rat.cast_mul,Rat.cast_sub]

theorem betaMeshArea_sound {G : Interval} {a : BetaNode} {cs : List BetaNode} {g : ℝ}
    (h : betaMeshValid G a cs) (gI : G.Contains g)
    (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi (a.time:ℝ)) ∧
      (∫ t in Ioi (a.time:ℝ), |normalizedBetaErrorSlope g t|) ≤ (betaMeshArea G a cs:ℝ) := by
  have gp : 0 ≤ g := G₀.trans gI.1
  have hg : |g| ≤ 1 := by rw [abs_of_nonneg gp]; exact gI.2.trans ((le_abs_self _).trans G₁)
  induction cs generalizing a with
  | nil =>
    obtain ⟨va,at2,H⟩ := h
    have t2 : (a.time:ℝ) = 2 := by exact_mod_cast at2
    have tI : (timeCell a a).Contains 2 := by
      change (a.time:ℝ) ≤ 2 ∧ 2 ≤ (a.time:ℝ)
      rw [t2]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨L,R⟩ := cellEncloses va va gI tI G₀ G₁
    rw [t2]
    exact ⟨(normalizedBetaErrorSlope_tail hg (by norm_num : (0:ℝ) < 2)).1,betaTailUpper_sound hg H gI L R⟩
  | cons b rest IH =>
    obtain ⟨va,ab,H,Q⟩ := h
    obtain ⟨I,L⟩ := betaCellArea_sound va (betaMesh_firstValid Q) ab H gI G₀ G₁
    obtain ⟨J,U⟩ := IH Q
    have ab' : (a.time:ℝ) ≤ (b.time:ℝ) := Rat.cast_le.mpr ab.le
    rw [← Ioc_union_Ioi_eq_Ioi ab']
    refine ⟨I.union J,?_⟩
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi I J]
    change _ ≤ ((betaCellArea G a b+betaMeshArea G b rest:ℚ):ℝ)
    rw [Rat.cast_add]
    exact add_le_add L U

end GLZ.WaveNodes
