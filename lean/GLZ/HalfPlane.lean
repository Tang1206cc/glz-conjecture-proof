module

public import GLZ.Roots
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Maps.Proper.Basic

/-! Elementary half-plane estimates used for extraction from a family of real pencils.
The estimates allow roots to have multiplicity. -/

@[expose] public section

namespace GLZ

open Polynomial Set

/-- All complex roots are in the open lower half-plane. -/
def Below (p : ℂ[X]) : Prop := ∀ z : ℂ, p.eval z = 0 → z.im < 0

private theorem norm_eval_factor (p : ℂ[X]) (z : ℂ) :
    ‖p.eval z‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖z-r‖).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
  congr 1
  exact p.roots.prod_hom' (normHom : ℂ →*₀ ℝ) (fun r => z-r) |>.symm

theorem below_eval_bound {p : ℂ[X]} (hp : Below p) {z : ℂ} (hz : 0 < z.im) :
    ‖p.leadingCoeff‖ * z.im^p.natDegree ≤ ‖p.eval z‖ := by
  rw [norm_eval_factor]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun _ => z.im) (fun r => ‖z-r‖)
    (fun _ _ => hz.le) (fun r hr => by
      have hs := Complex.im_le_norm (z-r)
      rw [Complex.sub_im] at hs
      linarith [hp r (isRoot_of_mem_roots hr)])
  simpa [Multiset.map_const', ← (IsAlgClosed.splits p).natDegree_eq_card_roots] using h

/-- Root confinement is preserved on a connected compact parameter space if
the degree is fixed, the coefficients vary continuously, and no root is real. -/
theorem below_through_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [PreconnectedSpace T] (p : T → ℂ[X]) (d : ℕ)
    (deg : ∀ t, (p t).natDegree = d) (hne : ∀ t, p t ≠ 0)
    (co : ∀ j, Continuous (fun t => (p t).coeff j))
    (ev : Continuous (fun q : T × ℂ => (p q.1).eval q.2))
    (nr : ∀ t z, (p t).eval z = 0 → z.im ≠ 0)
    (t₀ : T) (start : Below (p t₀)) : ∀ t, Below (p t) := by
  classical
  let : Nonempty T := ⟨t₀⟩
  let good : Set T := {t | Below (p t)}
  have lc (t : T) : (p t).leadingCoeff = (p t).coeff d := by rw [leadingCoeff, deg]
  have clc : Continuous (fun t => (p t).leadingCoeff) := by simpa only [lc] using co d
  have ce (z : ℂ) : Continuous (fun t => (p t).eval z) :=
    ev.comp (continuous_id.prodMk continuous_const)
  have closed : IsClosed good := by
    have as_inter : good = ⋂ z : {z : ℂ // 0 < z.im},
        {t | ‖(p t).leadingCoeff‖ * z.val.im^d ≤ ‖(p t).eval z.val‖} := by
      ext t
      simp only [good, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h z; simpa only [deg] using below_eval_bound h z.2
      · intro h z hz
        by_contra! hn
        have hpos := lt_of_le_of_ne hn (nr t z hz).symm
        have hh := h ⟨z, hpos⟩
        simp only [hz, norm_zero] at hh
        exact (not_lt_of_ge hh) (mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (hne t)))
          (pow_pos hpos d))
    rw [as_inter]
    exact isClosed_iInter fun z => isClosed_le (clc.norm.mul continuous_const) (ce z.val).norm
  have cb : Continuous (fun t => (p t).cauchyBound) := by
    simp only [Polynomial.cauchyBound, deg]
    apply Continuous.add _ continuous_const
    apply Continuous.div₀ _ clc.nnNorm (fun t => by simpa using hne t)
    exact Continuous.finset_sup_apply (fun j _ => (co j).nnNorm)
  obtain ⟨b, _, hm⟩ := isCompact_univ.exists_isMaxOn (f := fun t => (p t).cauchyBound)
    univ_nonempty cb.continuousOn
  let K := Metric.closedBall (0 : ℂ) ((p b).cauchyBound : ℝ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let bad : Set (T × K) := {q | 0 ≤ q.2.val.im ∧ (p q.1).eval q.2.val = 0}
  have bad_closed : IsClosed bad :=
    (isClosed_le continuous_const (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_snd))).inter (isClosed_eq
      (ev.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const)
  have proj : Prod.fst '' bad = goodᶜ := by
    ext t
    constructor
    · rintro ⟨⟨s, z⟩, hz, rfl⟩ hg
      exact (not_lt_of_ge hz.1) (hg z hz.2)
    · intro ht
      change ¬ (∀ z : ℂ, (p t).eval z = 0 → z.im < 0) at ht
      push Not at ht
      obtain ⟨z, hz, hi⟩ := ht
      have hbound := (show (p t).IsRoot z from hz).norm_lt_cauchyBound (hne t)
      have hmem : z ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact_mod_cast hbound.le.trans (hm (mem_univ t))
      exact ⟨⟨t, ⟨z,hmem⟩⟩, ⟨hi,hz⟩, rfl⟩
  have opn := isClosedMap_fst_of_compactSpace _ bad_closed
  rw [proj, isClosed_compl_iff] at opn
  have eqall := (show IsClopen good from ⟨closed, opn⟩).eq_univ ⟨t₀,start⟩
  intro t
  change t ∈ good
  rw [eqall]
  exact mem_univ t

/-- A uniform nonvanishing estimate for a real-rooted polynomial of bounded degree.
No leading coefficient appears, so the inequality survives a drop in degree. -/
theorem real_eval_comparison {p : ℂ[X]} (rr : ∀ r, p.eval r = 0 → r.im = 0)
    {D : ℕ} (hd : p.natDegree ≤ D) (w z : ℂ) (hz : z.im ≠ 0) :
    ‖p.eval w‖ ≤ (1 + ‖w-z‖ / |z.im|)^D * ‖p.eval z‖ := by
  let B := 1 + ‖w-z‖ / |z.im|
  have hi := abs_pos.mpr hz
  have hB : 1 ≤ B := by
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hi.le)
  have hfactor (r : ℂ) (hr : r ∈ p.roots) : ‖w-r‖ ≤ B * ‖z-r‖ := by
    have hy : |z.im| ≤ ‖z-r‖ := by
      simpa [Complex.sub_im, rr r (isRoot_of_mem_roots hr)] using Complex.abs_im_le_norm (z-r)
    calc
      ‖w-r‖ ≤ ‖w-z‖ + ‖z-r‖ := by
        convert norm_add_le (w-z) (z-r) using 1; ring_nf
      _ ≤ B * ‖z-r‖ := by
        have he : (‖w-z‖ / |z.im|) * |z.im| = ‖w-z‖ := div_mul_cancel₀ _ hi.ne'
        have hu := mul_le_mul_of_nonneg_left hy (div_nonneg (norm_nonneg (w-z)) hi.le)
        dsimp [B]
        linarith
  have hm := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun r => ‖w-r‖)
    (fun r => B * ‖z-r‖) (fun _ _ => norm_nonneg _) hfactor
  rw [Multiset.prod_map_mul] at hm
  simp only [Multiset.map_const', Multiset.prod_replicate,
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hm
  rw [norm_eval_factor, norm_eval_factor]
  change _ ≤ B^D * _
  calc
    _ ≤ ‖p.leadingCoeff‖ * (B ^ p.natDegree * _) := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
    _ ≤ ‖p.leadingCoeff‖ * (B ^ D * (p.roots.map (fun r => ‖z-r‖)).prod) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hd)
        (Multiset.prod_map_nonneg fun r _ => norm_nonneg (z-r))
    _ = _ := by ring

/-- Each coefficient through the degree of a polynomial with roots strictly
below the real axis is nonzero. Gauss–Lucas applies to successive derivatives. -/
theorem Below.coeff_ne {p : ℂ[X]} (hp : Below p) {h : ℕ} (hh : h ≤ p.natDegree) :
    p.coeff h ≠ 0 := by
  induction h generalizing p with
  | zero =>
    intro hc
    exact lt_irrefl (0:ℝ) (by simpa using hp 0 ((coeff_zero_eq_eval_zero p).symm.trans hc))
  | succ h ih =>
    have hdeg := natDegree_pos_iff_degree_pos.mp (show 0 < p.natDegree by omega)
    have derivBelow : Below p.derivative := by
      intro z hz
      have hne : p.derivative ≠ 0 := (derivative_ne_zero.mpr (by omega))
      have mem : z ∈ p.derivative.rootSet ℂ := by
        rw [mem_rootSet_of_ne hne]; simpa using hz
      have hu := rootSet_derivative_subset_convexHull_rootSet hdeg mem
      apply convexHull_min (t := {z : ℂ | z.im < 0}) _ (convex_halfSpace_lt Complex.imLm.isLinear 0) hu
      intro w hw
      exact hp w (by simpa using (mem_rootSet_of_ne (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree))).mp hw)
    have hd : h ≤ p.derivative.natDegree := by rw [natDegree_derivative]; omega
    have hv := ih derivBelow hd
    intro he
    exact hv (by simp [coeff_derivative, he])

end GLZ
