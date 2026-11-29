module

public import GLZ.BetaIntegerVertex
public import GLZ.BetaFixedMesh

/-! Assemble integer vertex checks with the fixed-point integration
certificate. Candidate data enters only after both checks are proved. -/

@[expose] public section

namespace GLZ.WaveNodes.BetaInteger

open GLZ.FixedIntervals

structure TickNode where
  t : ℤ
  lo : VertexTicks
  hi : VertexTicks

def TickNode.asNode (a : TickNode) : BetaNode :=
  ⟨timeValue a.t,a.lo.asVertex,a.hi.asVertex⟩

def TickNode.Check (a : TickNode) (L U : StationWindow) (k : ℕ) : Bool :=
  decide (a.lo.Valid L (71*(k:ℤ)) a.t) &&
    decide (a.hi.Valid U (71*((k+1:ℕ):ℤ)) a.t)

private theorem node_encloses {k : ℕ} {a : TickNode} {L U : StationWindow}
    (hL : L.Valid (71*(k:ℤ))) (hU : U.Valid (71*((k+1:ℕ):ℤ)))
    (c : a.Check L U k = true) : BetaFixed.NodeEncloses (betaParameterInterval k) a.asNode := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨t,l₁,r₁⟩ := VertexTicks.sound hL (of_decide_eq_true l)
  obtain ⟨_,l₂,r₂⟩ := VertexTicks.sound hU (of_decide_eq_true u)
  have gl : parameter (71*(k:ℤ)) = (betaParameterInterval k).lower := by
    simp only [parameter,parameterDen,betaParameterInterval,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  have gr : parameter (71*((k+1:ℕ):ℤ)) = (betaParameterInterval k).upper := by
    simp only [parameter,parameterDen,betaParameterInterval,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  rw [gl] at l₁ r₁
  rw [gr] at l₂ r₂
  exact ⟨t,l₁,r₁,l₂,r₂⟩

theorem slab_of_integer_mesh (k : ℕ) (L U : StationWindow) (a : TickNode) (xs : List TickNode)
    (hL : L.Valid (71*(k:ℤ))) (hU : U.Valid (71*((k+1:ℕ):ℤ)))
    (N : BetaFixed.NormalizerValid (betaParameterInterval k))
    (T : a.asNode.time = 1/256)
    (V : (a::xs).all (fun b => b.Check L U k) = true)
    (C : BetaFixed.meshCells (betaParameterInterval k) a.asNode (xs.map TickNode.asNode) = true)
    (A : 5*BetaFixed.meshArea (betaParameterInterval k) a.asNode (xs.map TickNode.asNode) ≤ 17*scale) :
    BetaFixed.ReadySlabCertificate k := by
  have E (b : TickNode) (hb : b ∈ a::xs) : BetaFixed.NodeEncloses (betaParameterInterval k) b.asNode :=
    node_encloses hL hU (List.all_eq_true.mp V _ hb)
  refine ⟨N,a.asNode,xs.map TickNode.asNode,T,BetaFixed.meshReady_of_cells
    (E a List.mem_cons_self) (fun b hb => ?_) C,A⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact E y (List.mem_cons_of_mem _ hy)

end GLZ.WaveNodes.BetaInteger
