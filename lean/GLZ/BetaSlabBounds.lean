module

public import GLZ.BetaMesh

/-! The compact time range is covered by the checked parameter slabs.
Together with the stationary interval this yields a uniform bound of four. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set MeasureTheory GLZ.RationalIntervals

def betaParameterInterval (k : ℕ) : Interval :=
  ⟨71*(k:ℚ)/10000,71*((k+1:ℕ):ℚ)/10000⟩

def BetaSlabCertificate (k : ℕ) : Prop :=
  ∃ a : BetaNode, ∃ cs : List BetaNode,
    a.time = 1/256 ∧ betaMeshValid (betaParameterInterval k) a cs ∧
      betaMeshArea (betaParameterInterval k) a cs ≤ 17/5

theorem betaParameterInterval_cover {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    ∃ k < 100, (betaParameterInterval k).Contains g := by
  let y := g*10000/71
  let n := Nat.floor y
  have yp : 0 ≤ y := by have p := hg.1; unfold y; positivity
  have yu : y ≤ 100 := by unfold y; linarith only [hg.2]
  have l : (n:ℝ) ≤ y := Nat.floor_le yp
  have u : y < (n:ℝ)+1 := Nat.lt_floor_add_one y
  have cell {k : ℕ} (lo : (k:ℝ) ≤ y) (hi : y ≤ (k:ℝ)+1) :
      (betaParameterInterval k).Contains g := by
    unfold Interval.Contains betaParameterInterval
    push_cast
    unfold y at lo hi
    constructor <;> linarith only [lo,hi]
  by_cases h : n < 100
  · exact ⟨n,h,cell l u.le⟩
  · have N : (100:ℝ) ≤ n := by exact_mod_cast (le_of_not_gt h)
    have y100 : y = 100 := yu.antisymm (N.trans l)
    exact ⟨99,by decide,cell (by rw [y100]; norm_num) (by rw [y100]; norm_num)⟩

theorem betaSlab_sound {k : ℕ} (hk : k < 100) (c : BetaSlabCertificate k) {g : ℝ}
    (hg : (betaParameterInterval k).Contains g) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi (1/256)) ∧
      (∫ t in Ioi (1/256), |normalizedBetaErrorSlope g t|) ≤ 17/5 := by
  obtain ⟨a,cs,t₀,V,O⟩ := c
  have l : (0:ℝ) ≤ ((betaParameterInterval k).lower:ℝ) := by
    unfold betaParameterInterval
    push_cast
    positivity
  have u : |((betaParameterInterval k).upper:ℝ)| ≤ 1 := by
    unfold betaParameterInterval
    push_cast
    have n : (k:ℝ)+1 ≤ 100 := by exact_mod_cast (Nat.succ_le_of_lt hk)
    rw [abs_of_nonneg (by positivity)]
    linarith only [n]
  obtain ⟨I,L⟩ := betaMeshArea_sound V hg l u
  have E : (a.time:ℝ) = 1/256 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using congrArg (fun w : ℚ => (w:ℝ)) t₀
  rw [E] at I L
  have U : (betaMeshArea (betaParameterInterval k) a cs:ℝ) ≤ 17/5 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr O
  exact ⟨I,L.trans U⟩

theorem betaVariation_of_certified_slabs (h : ∀ k < 100, BetaSlabCertificate k)
    {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioi 0) ∧
      (∫ t in Ioi 0, |normalizedBetaErrorSlope g t|) ≤ 4 := by
  obtain ⟨k,kb,C⟩ := betaParameterInterval_cover hg
  obtain ⟨i₀,b₀⟩ := normalizedBetaErrorSlope_small_integral hg
  obtain ⟨i₁,b₁⟩ := betaSlab_sound kb (h k kb) C
  have i : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioc 0 (1/256)) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr i₀
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1/256)]
  refine ⟨i.union i₁,?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i i₁,integral_Ioc_eq_integral_Ioo]
  linarith only [b₀,b₁]

end GLZ.WaveNodes
