module

public import GLZ.Grid
public import GLZ.Packed
import Init.Data.Int.Bitwise.Lemmas

/-! Soundness of shared-base modular evaluations, including the sorted real
root brackets reconstructed from their signed residues. -/

@[expose] public section

namespace GLZ.ModularNumbers

open GLZ.Dyadic Polynomial

private theorem pack_spec (w : ℕ) (cs : List ℤ) : pack w cs = Packed.encode (2^w) cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [pack,Packed.encode,Int.shiftLeft_eq,ih,mul_comm]

private theorem absSum_spec (cs : List ℤ) : (absSum cs : ℤ) = Packed.mass cs := by
  have aux (v : ℕ) (as : List ℤ) :
      ((as.foldl (fun n (a:ℤ) => n+a.natAbs) v : ℕ) : ℤ) = (v:ℤ)+Packed.mass as := by
    induction as generalizing v with
    | nil => simp [Packed.mass]
    | cons a as ih => simp only [List.foldl_cons,ih,Nat.cast_add,Packed.mass,add_assoc]
  simpa [absSum] using aux 0 cs

private theorem mass_reverse (cs : List ℤ) : Packed.mass cs.reverse = Packed.mass cs := by
  have happ (as bs : List ℤ) : Packed.mass (as++bs) = Packed.mass as + Packed.mass bs := by
    induction as with
    | nil => simp [Packed.mass]
    | cons a as ih => simp [Packed.mass,ih,add_assoc]
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [Packed.mass,happ,ih,add_comm]

private theorem bounded {w E n m : ℕ} (h : boundOK w E n m) {q : Point} (he : q.exponent ≤ E) :
    2*(q.den^n*(m:ℤ)) < q.den*(2:ℤ)^w + q.mantissa := by
  have hu : 2*m*2^(E*n) < 2^w := by simpa [boundOK,Nat.shiftLeft_eq,mul_assoc] using h
  have hu' : (2:ℤ)*(m:ℤ)*2^(E*n) < (2:ℤ)^w := by exact_mod_cast hu
  have hy : 2^(q.exponent*n) ≤ (2:ℤ)^(E*n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n he)
  have hden : (1:ℤ) ≤ q.den := q.den_pos
  have hpow : (0:ℤ) ≤ 2^w := by positivity
  rw [Point.den,← pow_mul]
  calc 2*(2^(q.exponent*n)*(m:ℤ)) ≤ 2*m*2^(E*n) := by
         nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(m:ℤ) by positivity)]
       _ < 2^w := hu'
       _ ≤ (2:ℤ)^q.exponent*2^w+q.mantissa := by
         change 2^w ≤ q.den*2^w+q.mantissa
         nlinarith [mul_nonneg (sub_nonneg.mpr hden) hpow,Nat.cast_nonneg (α := ℤ) q.mantissa]

private theorem residueValue_spec {w E : ℕ} {cs : List ℤ} (hb : boundOK w E cs.length (absSum cs))
    {q : Point} (he : q.exponent ≤ E) (hq : (q.mantissa:ℤ) ≤ q.den) :
    residueValue w cs.length (pack w cs) q = Packed.homogeneous q.mantissa q.den cs := by
  let M : ℤ := q.den*2^w+q.mantissa
  let word := pack w cs
  have hM : ((1:ℤ) <<< (w+q.exponent)) + q.mantissa = M := by
    simp [M,Point.den,Int.shiftLeft_eq,pow_add,mul_comm]
  have hr : word%M ≡ Packed.encode (2^w) cs [ZMOD M] := by
    change (word%M)%M = Packed.encode (2^w) cs % M
    simp [word,pack_spec]
  have hmul : ((word%M) <<< (q.exponent*cs.length)) = q.den^cs.length*(word%M) := by
    simp [Int.shiftLeft_eq,Point.den,pow_mul,mul_comm]
  have hw := bounded hb he
  rw [absSum_spec] at hw
  have eq := Packed.exact_from_residue (m := (q.mantissa:ℤ)) (by positivity) hq hw hr
  change Packed.centered (((1:ℤ) <<< (w+q.exponent))+q.mantissa) _ = _
  rw [hM]
  change Packed.centered M ((word%M) <<< (q.exponent*cs.length)) = _
  rw [hmul]
  exact eq

private theorem rawSign_sound {w E : ℕ} {cs : List ℤ} (hw : boundOK w E cs.length (absSum cs))
    {q : Point} (hq : (q.mantissa:ℤ) ≤ q.den) (hn : rawSign w E cs.length cs (pack w cs) q ≠ 0) :
    0 < (rawSign w E cs.length cs (pack w cs) q : ℝ)*Dyadic.evaluate cs (-q.mag) := by
  by_cases he : q.exponent ≤ E
  · simp only [rawSign,he,↓reduceIte,residueValue_spec hw he hq] at hn ⊢
    let v := Packed.homogeneous (q.mantissa:ℤ) q.den cs
    have V : ((v : ℤ):ℝ) = (q.den:ℝ)^cs.length * Dyadic.evaluate cs (-q.mag) := by
      simpa only [v,Point.mag,Int.cast_natCast,neg_div] using
        Packed.homogeneous_value (m := (q.mantissa:ℤ)) q.den_pos.ne' cs
    have hd : (0:ℝ) < (q.den:ℝ)^cs.length := pow_pos (by exact_mod_cast q.den_pos) _
    change 0 < ((v.sign : ℤ):ℝ)*Dyadic.evaluate cs (-q.mag)
    change v.sign ≠ 0 at hn
    rcases lt_trichotomy v 0 with h | h | h
    · have hv : (v:ℝ) < 0 := by exact_mod_cast h
      rw [V] at hv
      simpa [Int.sign_eq_neg_one_of_neg h] using neg_of_mul_neg_right hv hd.le
    · simp [h] at hn
    · have hv : (0:ℝ) < v := by exact_mod_cast h
      rw [V] at hv
      simpa [Int.sign_eq_one_of_pos h] using pos_of_mul_pos_right hv hd.le
  · simpa only [rawSign,he,↓reduceIte] using
      (Dyadic.sign_sound (by decide : 0 < Dyadic.scale) hq (by simpa [rawSign,he] using hn))

theorem splits_of_check {E d : ℕ} {cs : List ℤ} {xs : List Sample}
    (hp : (ofCoeffList cs).map (Int.castRingHom ℝ) ≠ 0)
    (hd : ((ofCoeffList cs).map (Int.castRingHom ℝ)).natDegree = d) (hc : check E cs d xs) :
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).Splits ∧
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).roots.Nodup := by
  obtain ⟨bw,test⟩ := Bool.and_eq_true_iff.mp hc
  have hcs : cs ≠ [] := by intro hh; simp [hh,ofCoeffList_nil] at hp
  have eqsum : absSum cs.reverse = absSum cs := by
    exact_mod_cast (absSum_spec cs.reverse).trans ((mass_reverse cs).trans (absSum_spec cs).symm)
  have rev : boundOK (width E cs) E cs.reverse.length (absSum cs.reverse) := by simpa [eqsum] using bw
  apply Dyadic.splits_of_oracle (xs := xs) _ hp hd test
  intro s hsv hn
  apply Dyadic.chartSign_sound _ _ hcs hsv hn
  · exact fun _ hq hn => rawSign_sound bw hq hn
  · intro q hq hn
    simpa only [List.length_reverse] using rawSign_sound rev hq (by simpa using hn)

end GLZ.ModularNumbers
