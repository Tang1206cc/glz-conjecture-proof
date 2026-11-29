module

public import GLZ.ModularGrid
public import GLZ.FiniteCheck

@[expose] public section

namespace GLZ.ModularNumbers

theorem roots_of_column {k i : ℕ} (hi : i < k) (hc : ColumnCertificate k i) :
    RealRooted (A k i) ∧ ((A k i).map (Int.castRingHom ℂ)).roots.Nodup := by
  obtain ⟨xs,hxs⟩ := hc
  exact Dyadic.roots_of_reduced (by omega) (Rows.reduced_spec hi.le)
    fun hp hd => splits_of_check hp hd hxs

end GLZ.ModularNumbers
