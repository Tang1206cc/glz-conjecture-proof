module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! A simple inverse fiber stays unique along a continuous path, provided
the fibers stay inside a compact set and their derivatives are nonzero. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter
open scoped Topology

private theorem near_regular_preimage {f : ℂ → ℂ} {x d : ℂ}
    (df : HasStrictDerivAt f d x) (dn : d ≠ 0) {U : Set ℂ} (hU : U ∈ 𝓝 x) :
    ∀ᶠ b in 𝓝 (f x), ∃ y ∈ U, f y = b := by
  let g := df.localInverse f d x dn
  have E : g (f x) = x := (df.eventually_left_inverse dn).self_of_nhds
  have C : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    have H := (HasStrictDerivAt.hasDerivAt (df.to_localInverse dn)).continuousAt
    change Tendsto g (𝓝 (f x)) (𝓝 (g (f x))) at H
    simpa only [E] using H
  filter_upwards [C.eventually hU,df.eventually_right_inverse dn] with b hb eq
  exact ⟨g b,hb,eq⟩

theorem existsUnique_regular_fiber_along_path {f : ℂ → ℂ}
    {K : Set ℂ} (Kc : IsCompact K) (cf : ContinuousOn f K) {γ : ℝ → ℂ} (cg : Continuous γ)
    (regular : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ K, f z = γ t →
      z ∈ interior K ∧ ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt f d z)
    (start : ∃! z : ℂ, z ∈ K ∧ f z = γ 0) :
    ∀ t ∈ Icc (0:ℝ) 1, ∃! z : ℂ, z ∈ K ∧ f z = γ t := by
  classical
  let S : Set ℝ := {t | ∃! z : ℂ, z ∈ K ∧ f z = γ t}
  have cover : Icc (0:ℝ) 1 ⊆ interior S ∪ interior Sᶜ := by
    intro t ht
    by_cases h : t ∈ S
    · left
      apply mem_interior_iff_mem_nhds.mpr
      obtain ⟨x,⟨hx,ex⟩,uniq⟩ := h
      obtain ⟨hxi,d,dn,df⟩ := regular t ht x hx ex
      let g := df.localInverse f d x dn
      let U := interior {z | g (f z) = z}
      have uo : IsOpen U := isOpen_interior
      have xu : x ∈ U := mem_interior_iff_mem_nhds.mpr (df.eventually_left_inverse dn)
      have Ui : InjOn f U := by
        intro y hy z hz e
        exact (interior_subset hy).symm.trans ((congrArg g e).trans (interior_subset hz))
      have hc : IsClosed (f '' (K \ U)) :=
        ((Kc.diff uo).image_of_continuousOn (cf.mono diff_subset)).isClosed
      have H : γ t ∈ (f '' (K \ U))ᶜ := by
        rintro ⟨z,hz,e⟩
        exact hz.2 ((uniq z ⟨hz.1,e⟩).symm ▸ xu)
      have near : ∀ᶠ u in 𝓝 t, ∃ y ∈ K ∩ U, f y = γ u := by
        have H : ∀ᶠ b in 𝓝 (γ t), ∃ y ∈ K ∩ U, f y = b := ex ▸
          near_regular_preimage df dn (inter_mem (mem_interior_iff_mem_nhds.mp hxi) (uo.mem_nhds xu))
        exact cg.continuousAt.tendsto.eventually H
      have far : ∀ᶠ u in 𝓝 t, γ u ∈ (f '' (K \ U))ᶜ :=
        cg.continuousAt.tendsto.eventually (hc.isOpen_compl.mem_nhds H)
      filter_upwards [near,far] with u ⟨y,hy,ey⟩ hu
      refine ⟨y,⟨hy.1,ey⟩,?_⟩
      intro z hz
      have zu : z ∈ U := by by_contra! J; exact hu ⟨z,⟨hz.1,J⟩,hz.2⟩
      exact Ui zu hy.2 (hz.2.trans ey.symm)
    · right
      apply mem_interior_iff_mem_nhds.mpr
      by_cases f₀ : ∃ x ∈ K, f x = γ t
      · obtain ⟨x,hx,ex⟩ := f₀
        have f₁ : ∃ y ∈ K, f y = γ t ∧ y ≠ x := by
          by_contra! J
          exact h ⟨x,⟨hx,ex⟩,fun y hy => J y hy.1 hy.2⟩
        obtain ⟨y,hy,ey,yx⟩ := f₁
        obtain ⟨U,V,Uo,Vo,xU,yV,D⟩ := t2_separation yx.symm
        obtain ⟨I,d,dn,df⟩ := regular t ht x hx ex
        obtain ⟨J,e,en,ef⟩ := regular t ht y hy ey
        have E₁ : ∀ᶠ u in 𝓝 t, ∃ z ∈ K ∩ U, f z = γ u := by
          have H : ∀ᶠ b in 𝓝 (γ t), ∃ z ∈ K ∩ U, f z = b := ex ▸
            near_regular_preimage df dn (inter_mem (mem_interior_iff_mem_nhds.mp I) (Uo.mem_nhds xU))
          exact cg.continuousAt.tendsto.eventually H
        have E₂ : ∀ᶠ u in 𝓝 t, ∃ z ∈ K ∩ V, f z = γ u := by
          have H : ∀ᶠ b in 𝓝 (γ t), ∃ z ∈ K ∩ V, f z = b := ey ▸
            near_regular_preimage ef en (inter_mem (mem_interior_iff_mem_nhds.mp J) (Vo.mem_nhds yV))
          exact cg.continuousAt.tendsto.eventually H
        filter_upwards [E₁,E₂] with u ⟨z,hz,ez⟩ ⟨w,hw,ew⟩
        intro uniq
        have eq := (show ∃! v : ℂ, v ∈ K ∧ f v = γ u from uniq).unique ⟨hz.1,ez⟩ ⟨hw.1,ew⟩
        exact (Set.disjoint_left.mp D hz.2) (eq.symm ▸ hw.2)
      · have H : γ t ∈ (f '' K)ᶜ := by rintro ⟨x,hx,ex⟩; exact f₀ ⟨x,hx,ex⟩
        have E : ∀ᶠ u in 𝓝 t, γ u ∈ (f '' K)ᶜ := cg.continuousAt.tendsto.eventually
          ((Kc.image_of_continuousOn cf).isClosed.isOpen_compl.mem_nhds H)
        filter_upwards [E] with u hu
        rintro ⟨x,hx,_⟩
        exact hu ⟨x,hx.1,hx.2⟩
  have dis : Disjoint (interior S) (interior Sᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  have start' : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rcases (convex_Icc (0:ℝ) 1).isPreconnected.subset_or_subset isOpen_interior isOpen_interior dis cover with h | h
  · exact fun t ht => interior_subset (h ht)
  · exact (interior_subset (h start') (show (0:ℝ) ∈ S from start)).elim

end GLZ.WaveNodes
