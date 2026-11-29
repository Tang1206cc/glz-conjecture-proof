module

public import GLZ.Grid
public import GLZ.Rows

/-! Decode a bit mask of dyadic sampling positions and connect the resulting
finite certificate to the original Jacobi–Stirling numerator. -/

@[expose] public section

namespace GLZ.Dyadic

open Polynomial

/-- Lift any sound reduced-polynomial certificate to the original numerator. -/
theorem roots_of_reduced {h i : ℕ} (hk : 0 < h+i) {cs : List ℤ}
    (he : ofCoeffList cs = reduced h i)
    (verify : let p := (ofCoeffList cs).map (Int.castRingHom ℝ)
      p ≠ 0 → p.natDegree = 2*h+i-1 → p.Splits ∧ p.roots.Nodup) :
    RealRooted (numerator h i) ∧ ((numerator h i).map (Int.castRingHom ℂ)).roots.Nodup := by
  let r := (reduced h i).map (Int.castRingHom ℝ)
  have hr : reduced h i ≠ 0 := by
    intro hz
    have h := (reduced_shape h i hk).top
    simp [hz] at h
  have hp : r ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr hr
  have hd : r.natDegree = 2*h+i-1 := by
    rw [show r.natDegree = (reduced h i).natDegree from
      natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _,
      reduced,natDegree_divX_eq_natDegree_tsub_one,numerator_natDegree]
  have hh := verify (he ▸ hp) (he ▸ hd)
  rw [he] at hh
  obtain ⟨hs,nodup⟩ := hh
  have eqmap : r.map Complex.ofRealHom = (reduced h i).map (Int.castRingHom ℂ) := by
    dsimp only [r]
    rw [Polynomial.map_map,show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
      Int.castRingHom ℂ from Subsingleton.elim _ _]
  constructor
  · intro z hz
    rw [← X_mul_reduced h i hk,Polynomial.map_mul,map_X,eval_mul,eval_X] at hz
    rcases mul_eq_zero.mp hz with rfl | hz
    · simp
    rw [← eqmap] at hz
    obtain ⟨v,hv⟩ := hs.mem_range_of_isRoot hp (show _ from hz)
    exact hv ▸ Complex.ofReal_im v
  · have hne : (reduced h i).map (Int.castRingHom ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hr
    have hzero : (0:ℂ) ∉ ((reduced h i).map (Int.castRingHom ℂ)).roots := by
      intro hz
      have ez := (isRoot_of_mem_roots hz : ((reduced h i).map (Int.castRingHom ℂ)).eval 0 = 0)
      change ((reduced h i).map (Int.castRingHom ℂ)).eval 0 = 0 at ez
      rw [← coeff_zero_eq_eval_zero,coeff_map,reduced_constant _ _ hk] at ez
      have hpos := Nat.choose_pos (show i ≤ h+i by omega)
      change ((((h+i).choose i : ℤ) : ℂ)) = 0 at ez
      exact hpos.ne' (by exact_mod_cast ez)
    have hnd : ((reduced h i).map (Int.castRingHom ℂ)).roots.Nodup := by
      rw [← eqmap,hs.roots_map_of_injective Complex.ofReal_injective]
      exact nodup.map Complex.ofReal_injective
    rw [← X_mul_reduced h i hk,Polynomial.map_mul,map_X,roots_mul (mul_ne_zero X_ne_zero hne),roots_X,
      Multiset.singleton_add]
    exact Multiset.nodup_cons.mpr ⟨hzero,hnd⟩

theorem roots_of_reduced_check {h i : ℕ} (hk : 0 < h+i) {cs : List ℤ}
    (he : ofCoeffList cs = reduced h i) {xs : List Sample}
    (hc : check scale cs (2*h+i-1) xs) :
    RealRooted (numerator h i) ∧ ((numerator h i).map (Int.castRingHom ℂ)).roots.Nodup :=
  roots_of_reduced hk he fun hp hd => splits_of_check (by decide : 0 < scale) hp hd hc

theorem roots_of_orderCheck {k first i : ℕ} {grid : List Point} {masks : List ℕ}
    (h : orderCheck k first grid masks) (lo : first ≤ i) (hi : i < k) :
    RealRooted (A k i) ∧ ((A k i).map (Int.castRingHom ℂ)).roots.Nodup := by
  have ii := List.all_eq_true.mp h (i-first) (List.mem_range.mpr (by omega))
  dsimp only at ii
  rw [show first+(i-first) = i by omega] at ii
  exact roots_of_reduced_check (by omega) (Rows.reduced_spec hi.le) ii

theorem realRooted_of_orderCheck {k first i : ℕ} {grid : List Point} {masks : List ℕ}
    (h : orderCheck k first grid masks) (lo : first ≤ i) (hi : i < k) : RealRooted (A k i) := by
  exact (roots_of_orderCheck h lo hi).1

end GLZ.Dyadic
