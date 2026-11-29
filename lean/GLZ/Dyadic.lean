module

public import GLZ.Arithmetic
public import GLZ.Certificates

/-! Rigorous fixed-point evaluation for the two halves of the negative real axis.
A rounded Horner step incurs less than one integer unit. On [-1,0] the error
from all remaining steps therefore costs at most the length of the list. -/

@[expose] public section

namespace GLZ.Dyadic

open Polynomial

noncomputable def Point.mag (q : Point) : ℝ := q.mantissa / (q.den : ℝ)

theorem Point.den_pos (q : Point) : 0 < q.den := by unfold Point.den; positivity

theorem Point.mag_mem {q : Point} (h : (q.mantissa : ℤ) ≤ q.den) :
    0 ≤ q.mag ∧ q.mag ≤ 1 := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le,
    (div_le_one hd).mpr (by exact_mod_cast h)⟩

private theorem div_error (a b : ℤ) (hb : 0 < b) :
    |(a / b : ℤ) - (a : ℝ) / b| ≤ 1 := by
  have hd : (0 : ℝ) < b := by exact_mod_cast hb
  have h₀ := Int.emod_nonneg a hb.ne'
  have h₁ := Int.emod_lt_of_pos a hb
  have he := Int.emod_add_mul_ediv a b
  have he' : ((a%b : ℤ) : ℝ) + (b : ℝ) * ((a/b : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast he
  have hz : (0 : ℝ) ≤ ((a%b : ℤ) : ℝ) := by exact_mod_cast h₀
  have hl : ((a%b : ℤ) : ℝ) < (b : ℝ) := by exact_mod_cast h₁
  have id : ((a/b : ℤ) : ℝ) - (a : ℝ)/b = -((a%b : ℤ) : ℝ)/b := by
    field_simp
    linarith
  rw [id, abs_div, abs_neg, abs_of_nonneg hz, abs_of_pos hd]
  exact (div_le_one hd).mpr hl.le

theorem rounded_error (scale : ℤ) (q : Point) (hq : (q.mantissa : ℤ) ≤ q.den)
    (cs : List ℤ) :
    |((rounded scale q cs : ℤ) : ℝ) -
      (scale : ℝ) * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-q.mag)| ≤ cs.length := by
  induction cs with
  | nil => simp [rounded, ofCoeffList_nil]
  | cons a cs ih =>
    let v := rounded scale q cs
    let exactValue := (scale : ℝ) * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-q.mag)
    let floorValue := (((q.mantissa : ℤ)*v/q.den : ℤ) : ℝ)
    have err : |q.mag*(v : ℝ) - floorValue| ≤ 1 := by
      have h := div_error ((q.mantissa : ℤ)*v) q.den q.den_pos
      simpa only [Point.mag, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div, abs_sub_comm,
        floorValue] using h
    have ih' : |(v : ℝ) - exactValue| ≤ cs.length := ih
    have hq' := Point.mag_mem hq
    have bound : |q.mag*(exactValue-(v : ℝ))| ≤ cs.length := by
      rw [abs_mul, abs_of_nonneg hq'.1, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right hq'.2 (abs_nonneg _)).trans (by simpa using ih')
    have he : (((rounded scale q (a::cs) : ℤ) : ℝ) -
        (scale : ℝ) * (ofCoeffList (a::cs)).eval₂ (Int.castRingHom ℝ) (-q.mag)) =
        (q.mag*(v : ℝ)-floorValue) + q.mag*(exactValue-(v : ℝ)) := by
      simp only [rounded, ofCoeffList_cons, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
        Int.cast_sub, Int.cast_mul, show (Int.castRingHom ℝ) a = (a : ℝ) from rfl]
      dsimp only [v, floorValue, exactValue]
      ring
    rw [he]
    simpa only [List.length_cons, Nat.cast_add_one] using
      (abs_add_le _ _).trans ((add_le_add err bound).trans_eq (add_comm _ _))

theorem sign_sound {scale : ℤ} (hs : 0 < scale) {q : Point} (hq : (q.mantissa : ℤ) ≤ q.den)
    {cs : List ℤ} (hne : sign scale q cs ≠ 0) :
    0 < (sign scale q cs : ℝ) * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-q.mag) := by
  have he := abs_le.mp (rounded_error scale q hq cs)
  have hs' : (0 : ℝ) < scale := by exact_mod_cast hs
  by_cases h : (cs.length : ℤ) < rounded scale q cs
  · have hh : (cs.length : ℝ) < (rounded scale q cs : ℝ) := by exact_mod_cast h
    have hm : 0 < (scale : ℝ) * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-q.mag) := by linarith
    simpa [sign, h] using (pos_of_mul_pos_right hm hs'.le)
  by_cases h' : rounded scale q cs < -(cs.length : ℤ)
  · have hh : (rounded scale q cs : ℝ) < -(cs.length : ℝ) := by exact_mod_cast h'
    have hm : (scale : ℝ) * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-q.mag) < 0 := by linarith
    simpa [sign, h, h'] using (neg_of_mul_neg_right hm hs'.le)
  · exact (hne (by simp [sign, h, h'])).elim

end GLZ.Dyadic
