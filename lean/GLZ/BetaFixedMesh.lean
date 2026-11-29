module

public import GLZ.BetaFixedCell
public import GLZ.BetaSlabBounds

/-! A fixed-point sum of outward-rounded cell areas. Every accepted
slab bounds the integral of the real Beta error slope. -/

@[expose] public section

namespace GLZ.WaveNodes.BetaFixed

open GLZ.FixedIntervals Set MeasureTheory

private theorem scaleR_pos : 0 < (scale:ℝ) := by exact_mod_cast scale_pos

def timeWidth (a b : BetaNode) : ℤ :=
  let T := fromRational (timeCell a b)
  T.upper-T.lower

def cellArea (S G : Interval) (a b : BetaNode) : ℤ :=
  upperTick (timeWidth a b*cellUpper S G a b) scale

def tailArea (G : RationalIntervals.Interval) (a : BetaNode) : ℤ :=
  (fromRational (RationalIntervals.point (betaTailUpper G (leftCell a a) (rightCell a a)))).upper

def meshArea (G : RationalIntervals.Interval) : BetaNode → List BetaNode → ℤ :=
  let F := fromRational G
  let S := normalization G
  let rec sum (a : BetaNode) : List BetaNode → ℤ
    | [] => tailArea G a
    | b::rest => cellArea S F a b+sum b rest
  sum

def meshValid (G : RationalIntervals.Interval) (a : BetaNode) : List BetaNode → Prop
  | [] => a.Valid G ∧ a.time = 2 ∧ BetaTailValid G (leftCell a a) (rightCell a a)
  | b::rest => a.Valid G ∧ a.time < b.time ∧ cellValid (fromRational G) a b ∧ meshValid G b rest

def meshCheck (G : RationalIntervals.Interval) (a : BetaNode) : List BetaNode → Bool
  | [] => decide (a.Valid G) && decide (a.time = 2) && decide (BetaTailValid G (leftCell a a) (rightCell a a))
  | b::rest => decide (a.Valid G) && decide (a.time < b.time) &&
      decide (cellValid (fromRational G) a b) && meshCheck G b rest

theorem meshCheck_eq {G : RationalIntervals.Interval} {a : BetaNode} {cs : List BetaNode} :
    meshCheck G a cs = true ↔ meshValid G a cs := by
  induction cs generalizing a with
  | nil => simp [meshCheck,meshValid,and_assoc]
  | cons b rest IH => simp [meshCheck,meshValid,IH,and_assoc]

structure NodeEncloses (G : RationalIntervals.Interval) (a : BetaNode) : Prop where
  time_pos : 0 < (a.time:ℝ)
  lo_left : a.lo.left.Contains (realBetaLeft G.lower a.time)
  lo_right : a.lo.right.Contains (realBetaRight G.lower a.time)
  hi_left : a.hi.left.Contains (realBetaLeft G.upper a.time)
  hi_right : a.hi.right.Contains (realBetaRight G.upper a.time)

private theorem nodeEncloses_of_valid {G : RationalIntervals.Interval} {a : BetaNode}
    (h : a.Valid G) : NodeEncloses G a := by
  obtain ⟨_,_,t₀,_⟩ := h.1
  obtain ⟨l,r⟩ := BetaVertex.sound h.1
  obtain ⟨L,R⟩ := BetaVertex.sound h.2
  exact ⟨Rat.cast_pos.mpr t₀,l,r,L,R⟩

def meshReady (G : RationalIntervals.Interval) (a : BetaNode) : List BetaNode → Prop
  | [] => NodeEncloses G a ∧ a.time = 2 ∧ BetaTailValid G (leftCell a a) (rightCell a a)
  | b::rest => NodeEncloses G a ∧ a.time < b.time ∧ cellValid (fromRational G) a b ∧ meshReady G b rest

private theorem meshReady_of_valid {G : RationalIntervals.Interval} {a : BetaNode} {cs : List BetaNode}
    (h : meshValid G a cs) : meshReady G a cs := by
  induction cs generalizing a with
  | nil => exact ⟨nodeEncloses_of_valid h.1,h.2⟩
  | cons b rest IH => exact ⟨nodeEncloses_of_valid h.1,h.2.1,h.2.2.1,IH h.2.2.2⟩

def meshCells (G : RationalIntervals.Interval) (a : BetaNode) : List BetaNode → Bool
  | [] => decide (a.time = 2) && decide (BetaTailValid G (leftCell a a) (rightCell a a))
  | b::rest => decide (a.time < b.time) && decide (cellValid (fromRational G) a b) && meshCells G b rest

theorem meshReady_of_cells {G : RationalIntervals.Interval} {a : BetaNode} {cs : List BetaNode}
    (v : NodeEncloses G a) (vs : ∀ b ∈ cs, NodeEncloses G b)
    (h : meshCells G a cs = true) : meshReady G a cs := by
  induction cs generalizing a with
  | nil => exact ⟨v,by simpa [meshCells] using h⟩
  | cons b rest IH =>
    have H : a.time < b.time ∧ cellValid (fromRational G) a b ∧ meshCells G b rest = true := by
      simpa only [meshCells,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    exact ⟨v,H.1,H.2.1,
      IH (vs b (by simp)) (fun x hx => vs x (List.mem_cons_of_mem _ hx)) H.2.2⟩

private theorem firstEncloses {G : RationalIntervals.Interval} {a : BetaNode} {cs : List BetaNode}
    (h : meshReady G a cs) : NodeEncloses G a := by
  cases cs with
  | nil => exact h.1
  | cons _ _ => exact h.1

private theorem beta_cell_encloses {G : RationalIntervals.Interval} {a b : BetaNode} {g t : ℝ}
    (va : NodeEncloses G a) (vb : NodeEncloses G b) (gI : G.Contains g) (tI : (timeCell a b).Contains t)
    (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    (leftCell a b).Contains (realBetaLeft g t) ∧ (rightCell a b).Contains (realBetaRight g t) := by
  have gCell : g ∈ Icc (G.lower:ℝ) (G.upper:ℝ) := gI
  have tCell : t ∈ Icc (a.time:ℝ) (b.time:ℝ) := tI
  have l := realBetaLeft_cell G₀ gCell G₁ va.time_pos tCell
  have r := realBetaRight_cell G₀ gCell G₁ va.time_pos tCell
  exact ⟨⟨vb.lo_left.1.trans l.1,l.2.trans va.hi_left.2⟩,
    ⟨va.lo_right.1.trans r.1,r.2.trans vb.hi_right.2⟩⟩

private theorem abs_error_measurable (g : ℝ) : Measurable (fun t => |normalizedBetaErrorSlope g t|) := by
  unfold normalizedBetaErrorSlope
  have E : Measurable (fun t : ℝ => 1/(2*t*Real.sqrt t)) := by fun_prop
  exact continuous_abs.measurable.comp (((measurable_deriv (realBetaDensity g)).div_const _).add E)

private theorem timeWidth_ge {a b : BetaNode} (hab : a.time ≤ b.time) :
    (b.time:ℝ)-(a.time:ℝ) ≤ (timeWidth a b:ℝ)/(scale:ℝ) := by
  let T := fromRational (timeCell a b)
  have l : T.Contains (a.time:ℝ) := fromRational_contains ⟨le_rfl,Rat.cast_le.mpr hab⟩
  have u : T.Contains (b.time:ℝ) := fromRational_contains ⟨Rat.cast_le.mpr hab,le_rfl⟩
  have v := sub_le_sub u.2 l.1
  change _ ≤ ((T.upper-T.lower:ℤ):ℝ)/scale
  push_cast
  rwa [sub_div]

private theorem integral_cell_le {G : RationalIntervals.Interval} {a b : BetaNode} {g : ℝ}
    (va : NodeEncloses G a) (vb : NodeEncloses G b) (hab : a.time ≤ b.time)
    (c : cellValid (fromRational G) a b) (gI : G.Contains g)
    (hS : (normalization G).Contains (betaDensityLeading g)⁻¹)
    (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    let J := Ioc (a.time:ℝ) (b.time:ℝ)
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) J ∧
      (∫ t in J, |normalizedBetaErrorSlope g t|) ≤
        (cellArea (normalization G) (fromRational G) a b:ℝ)/(scale:ℝ) := by
  let J := Ioc (a.time:ℝ) (b.time:ℝ)
  let H := cellUpper (normalization G) (fromRational G) a b
  let M := (H:ℝ)/(scale:ℝ)
  have Mp : 0 ≤ M := by
    unfold M H cellUpper Interval.absUpper
    exact div_nonneg (by exact_mod_cast (abs_nonneg _).trans (le_max_left _ _)) scaleR_pos.le
  have g₀ := G₀.trans gI.1
  have hg : |g| ≤ 1 := by rw [abs_of_nonneg g₀]; exact gI.2.trans ((le_abs_self _).trans G₁)
  have P (t : ℝ) (ht : t ∈ J) : |normalizedBetaErrorSlope g t| ≤ M := by
    have tI : (timeCell a b).Contains t := ⟨ht.1.le,ht.2⟩
    have l := beta_cell_encloses va vb gI tI G₀ G₁
    exact cellUpper_sound c hg (va.time_pos.trans ht.1) hS (fromRational_contains gI) tI l.1 l.2
  have i₀ : IntegrableOn (fun _ : ℝ => M) J :=
    (continuous_const.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have i : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) J :=
    i₀.mono' (abs_error_measurable g).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        rw [Real.norm_eq_abs,abs_abs]
        exact P t ht)
  refine ⟨i,(setIntegral_mono_on i i₀ measurableSet_Ioc P).trans ?_⟩
  have B : (a.time:ℝ) ≤ (b.time:ℝ) := Rat.cast_le.mpr hab
  unfold J
  rw [← intervalIntegral.integral_of_le B,intervalIntegral.integral_const,smul_eq_mul]
  calc
    _ ≤ ((timeWidth a b:ℝ)/(scale:ℝ))*M := mul_le_mul_of_nonneg_right (timeWidth_ge hab) Mp
    _ = ((timeWidth a b*H:ℤ):ℝ)/(scale:ℝ)/(scale:ℝ) := by unfold M; push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_upperTick scale_pos) scaleR_pos.le

private theorem meshArea_sound {G : RationalIntervals.Interval} {a : BetaNode} {cs : List BetaNode} {g : ℝ}
    (h : meshReady G a cs) (gI : G.Contains g) (S : NormalizerValid G)
    (G₀ : 0 ≤ (G.lower:ℝ)) (G₁ : |(G.upper:ℝ)| ≤ 1) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi (a.time:ℝ)) ∧
      (∫ t in Ioi (a.time:ℝ), |normalizedBetaErrorSlope g t|) ≤ (meshArea G a cs:ℝ)/(scale:ℝ) := by
  have hS := normalization_contains S gI
  have g₀ := G₀.trans gI.1
  have hg : |g| ≤ 1 := by rw [abs_of_nonneg g₀]; exact gI.2.trans ((le_abs_self _).trans G₁)
  induction cs generalizing a with
  | nil =>
    obtain ⟨va,at2,H⟩ := h
    have t2 : (a.time:ℝ) = 2 := by exact_mod_cast at2
    have tI : (timeCell a a).Contains 2 := by
      change (a.time:ℝ) ≤ 2 ∧ 2 ≤ (a.time:ℝ)
      rw [t2]
      exact ⟨le_rfl,le_rfl⟩
    obtain ⟨L,R⟩ := beta_cell_encloses va va gI tI G₀ G₁
    have b := betaTailUpper_sound hg H gI L R
    have c := (fromRational_contains
      (RationalIntervals.point_contains (betaTailUpper G (leftCell a a) (rightCell a a)))).2
    rw [t2]
    exact ⟨(normalizedBetaErrorSlope_tail hg (by norm_num : (0:ℝ) < 2)).1,b.trans c⟩
  | cons b rest IH =>
    obtain ⟨va,ab,c,hb⟩ := h
    obtain ⟨i,L⟩ := integral_cell_le va (firstEncloses hb) ab.le c gI hS G₀ G₁
    obtain ⟨j,R⟩ := IH hb
    have B : (a.time:ℝ) ≤ (b.time:ℝ) := Rat.cast_le.mpr ab.le
    rw [← Ioc_union_Ioi_eq_Ioi B]
    refine ⟨i.union j,?_⟩
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i j]
    change _ ≤ (↑(cellArea (normalization G) (fromRational G) a b+meshArea G b rest):ℝ)/scale
    push_cast
    rw [add_div]
    exact add_le_add L R

def SlabCertificate (k : ℕ) : Prop :=
  let G := betaParameterInterval k
  NormalizerValid G ∧ ∃ a : BetaNode, ∃ cs : List BetaNode,
    a.time = 1/256 ∧ meshValid G a cs ∧ 5*meshArea G a cs ≤ 17*scale

def ReadySlabCertificate (k : ℕ) : Prop :=
  let G := betaParameterInterval k
  NormalizerValid G ∧ ∃ a : BetaNode, ∃ cs : List BetaNode,
    a.time = 1/256 ∧ meshReady G a cs ∧ 5*meshArea G a cs ≤ 17*scale

theorem variation_of_ready_slabs (h : ∀ k < 100, ReadySlabCertificate k) {g : ℝ}
    (hg : g ∈ Icc (0:ℝ) (71/100)) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
      (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4 := by
  obtain ⟨k,kb,hg₀⟩ := betaParameterInterval_cover hg
  obtain ⟨hS,a,cs,aTime,V,A⟩ := h k kb
  let G := betaParameterInterval k
  have G₀ : (0:ℝ) ≤ (G.lower:ℝ) := by unfold G betaParameterInterval; push_cast; positivity
  have G₁ : |(G.upper:ℝ)| ≤ 1 := by
    unfold G betaParameterInterval
    push_cast
    have n : (k:ℝ)+1 ≤ 100 := by exact_mod_cast Nat.succ_le_of_lt kb
    rw [abs_of_nonneg (by positivity)]
    linarith only [n]
  obtain ⟨I₁,L₁⟩ := meshArea_sound V hg₀ hS G₀ G₁
  have t₀ : (a.time:ℝ) = 1/256 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q:ℝ)) aTime
  rw [t₀] at I₁ L₁
  have C : (meshArea G a cs:ℝ)/(scale:ℝ) ≤ 17/5 := by
    apply (div_le_iff₀ scaleR_pos).mpr
    have q : 5*(meshArea G a cs:ℝ) ≤ 17*(scale:ℝ) := by exact_mod_cast A
    linarith only [q]
  obtain ⟨I₀,L₀⟩ := normalizedBetaErrorSlope_small_integral hg
  have I : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioc 0 (1/256)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr I₀
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1/256)]
  refine ⟨I.union I₁,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi I I₁,integral_Ioc_eq_integral_Ioo]
  linarith only [L₀,L₁.trans C]

theorem variation_of_slabs (h : ∀ k < 100, SlabCertificate k) {g : ℝ}
    (hg : g ∈ Icc (0:ℝ) (71/100)) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
      (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4 := by
  apply variation_of_ready_slabs _ hg
  intro k hk
  obtain ⟨s,a,cs,t,v,w⟩ := h k hk
  exact ⟨s,a,cs,t,meshReady_of_valid v,w⟩

end GLZ.WaveNodes.BetaFixed
