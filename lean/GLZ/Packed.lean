module

public import GLZ.Dyadic
public import Mathlib.Data.Int.ModEq

/-! A packed coefficient evaluation at B can be reused for multiple dyadics.
The modulus d*B+m makes d*B congruent to -m. A strict coefficient bound
determines the signed homogeneous value from its residue without evaluating a
large homogeneous Horner product at each point. -/

@[expose] public section

namespace GLZ.Packed

open Polynomial

def encode (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::cs => a+B*encode B cs

def mass : List ℤ → ℤ
  | [] => 0
  | a::cs => (a.natAbs : ℤ) + mass cs

private theorem mass_nonneg (cs : List ℤ) : 0 ≤ mass cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact add_nonneg (Int.natCast_nonneg _) ih

def homogeneous (m d : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::cs => a*d^(cs.length+1) - m*homogeneous m d cs

theorem residue (B m d : ℤ) (cs : List ℤ) :
    d^cs.length * encode B cs ≡ homogeneous m d cs [ZMOD d*B+m] := by
  have hbase : d*B ≡ -m [ZMOD d*B+m] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  induction cs with
  | nil => simp [encode,homogeneous]
  | cons a cs ih =>
    have h := (hbase.mul ih).add_left (a*d^(cs.length+1))
    convert h using 1 <;> simp [encode,homogeneous,pow_succ] <;> ring

theorem homogeneous_bound {m d : ℤ} (hm : 0 ≤ m) (hmd : m ≤ d) (cs : List ℤ) :
    |homogeneous m d cs| ≤ d^cs.length * mass cs := by
  have hd : 0 ≤ d := hm.trans hmd
  induction cs with
  | nil => simp [homogeneous,mass]
  | cons a cs ih =>
    simp only [homogeneous,List.length_cons,mass]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hd _),abs_of_nonneg hm,Int.natCast_natAbs]
    have h := mul_le_mul hmd ih (abs_nonneg _) hd
    rw [pow_succ]
    nlinarith

theorem homogeneous_value {m d : ℤ} (hd : d ≠ 0) (cs : List ℤ) :
    ((homogeneous m d cs : ℤ) : ℝ) =
      (d : ℝ)^cs.length * (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) (-(m:ℝ)/d) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  induction cs with
  | nil => simp [homogeneous]
  | cons a cs ih =>
    simp only [homogeneous,Int.cast_sub,Int.cast_mul,Int.cast_pow,List.length_cons,ofCoeffList_cons,
      eval₂_add,eval₂_C,eval₂_mul,eval₂_X,show (Int.castRingHom ℝ) a = (a:ℝ) from rfl,ih,pow_succ]
    field_simp
    ring

/-- Balanced representative of a residue, with the tie assigned to the negative side. -/
def centered (M n : ℤ) : ℤ :=
  let r := n % M
  if 2*r < M then r else r-M

theorem centered_unique {M n v : ℤ} (hv : 2*|v| < M) (h : n ≡ v [ZMOD M]) :
    centered M n = v := by
  change n % M = v % M at h
  unfold centered
  rw [h]
  by_cases hz : 0 ≤ v
  · rw [abs_of_nonneg hz] at hv
    rw [Int.emod_eq_of_lt hz (by omega)]
    simp [hv]
  · rw [abs_of_neg (by omega : v<0)] at hv
    have hr : v%M = v+M := by
      calc v%M = (v+M)%M := by simp
           _ = v+M := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [hr]
    change (if 2*(v+M)<M then v+M else v+M-M) = v
    split <;> omega

/-- The caller can pass any congruent residue, including one obtained by
recursive division through products of moduli. -/
theorem exact_from_residue {B m d r : ℤ} {cs : List ℤ} (hm : 0 ≤ m) (hmd : m ≤ d)
    (hb : 2*(d^cs.length * mass cs) < d*B+m) (hr : r ≡ encode B cs [ZMOD d*B+m]) :
    centered (d*B+m) (d^cs.length*r) = homogeneous m d cs := by
  exact centered_unique (by linarith [homogeneous_bound hm hmd cs])
    ((hr.mul_left _).trans (residue B m d cs))

end GLZ.Packed
