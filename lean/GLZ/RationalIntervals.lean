module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor

/-! Closed rational interval operations for compact-arithmetic
certificates. Square-root bounds use integer square roots. -/

@[expose] public section

namespace GLZ.RationalIntervals

structure Interval where
  lower : ℚ
  upper : ℚ

def Interval.Contains (S : Interval) (x : ℝ) : Prop := (S.lower:ℝ) ≤ x ∧ x ≤ (S.upper:ℝ)

def point (x : ℚ) : Interval := ⟨x,x⟩

theorem point_contains (x : ℚ) : (point x).Contains (x:ℝ) := ⟨le_rfl,le_rfl⟩

def Interval.add (A B : Interval) : Interval := ⟨A.lower+B.lower,A.upper+B.upper⟩

theorem add_contains {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.add B).Contains (x+y) := by
  exact ⟨by simpa only [Interval.add,Rat.cast_add] using add_le_add hx.1 hy.1,
    by simpa only [Interval.add,Rat.cast_add] using add_le_add hx.2 hy.2⟩

def Interval.sub (A B : Interval) : Interval := ⟨A.lower-B.upper,A.upper-B.lower⟩

theorem sub_contains {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.sub B).Contains (x-y) := by
  exact ⟨by simpa only [Interval.sub,Rat.cast_sub] using sub_le_sub hx.1 hy.2,
    by simpa only [Interval.sub,Rat.cast_sub] using sub_le_sub hx.2 hy.1⟩

def Interval.neg (A : Interval) : Interval := ⟨-A.upper,-A.lower⟩

theorem neg_contains {A : Interval} {x : ℝ} (hx : A.Contains x) : A.neg.Contains (-x) := by
  exact ⟨by simpa only [Interval.neg,Rat.cast_neg] using neg_le_neg hx.2,
    by simpa only [Interval.neg,Rat.cast_neg] using neg_le_neg hx.1⟩

def Interval.mul (A B : Interval) : Interval :=
  let q₁ := A.lower*B.lower
  let q₂ := A.lower*B.upper
  let q₃ := A.upper*B.lower
  let q₄ := A.upper*B.upper
  ⟨min (min q₁ q₂) (min q₃ q₄),max (max q₁ q₂) (max q₃ q₄)⟩

private theorem segment_mul {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hy),
      (mul_le_mul_of_nonneg_right hb hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hy),
      (mul_le_mul_of_nonpos_right ha hy).trans (le_max_left _ _)⟩

theorem mul_contains {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y) :
    (A.mul B).Contains (x*y) := by
  have U := segment_mul hx.1 hx.2 y
  have lo := segment_mul hy.1 hy.2 (A.lower:ℝ)
  have hi := segment_mul hy.1 hy.2 (A.upper:ℝ)
  have P := min_le_min lo.1 hi.1
  have Q := max_le_max lo.2 hi.2
  simp only [mul_comm _ (A.lower:ℝ),mul_comm _ (A.upper:ℝ)] at P Q
  constructor
  · simpa only [Interval.mul,Rat.cast_min,Rat.cast_mul] using P.trans U.1
  · simpa only [Interval.mul,Rat.cast_max,Rat.cast_mul] using U.2.trans Q

def Interval.inv (A : Interval) : Interval := ⟨A.upper⁻¹,A.lower⁻¹⟩

theorem inv_contains {A : Interval} {x : ℝ} (hx : A.Contains x) (hp : 0 < A.lower) :
    A.inv.Contains x⁻¹ := by
  have lp : (0:ℝ) < (A.lower:ℝ) := Rat.cast_pos.mpr hp
  have x₀ := lp.trans_le hx.1
  have u₀ := x₀.trans_le hx.2
  exact ⟨by simpa only [Interval.inv,Rat.cast_inv] using (inv_le_inv₀ u₀ x₀).mpr hx.2,
    by simpa only [Interval.inv,Rat.cast_inv] using (inv_le_inv₀ x₀ lp).mpr hx.1⟩

def Interval.div (A B : Interval) : Interval := A.mul B.inv

theorem div_contains {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y)
    (hp : 0 < B.lower) : (A.div B).Contains (x/y) :=
  by rw [div_eq_mul_inv]; exact mul_contains hx (inv_contains hy hp)

def Interval.absUpper (A : Interval) : ℚ := max |A.lower| |A.upper|

theorem abs_le_absUpper {A : Interval} {x : ℝ} (hx : A.Contains x) :
    |x| ≤ (A.absUpper:ℝ) := by
  unfold Interval.absUpper
  rw [Rat.cast_max,Rat.cast_abs,Rat.cast_abs,abs_le]
  refine ⟨?_,hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hx.1)

def sqrtPoint (bits : ℕ) (r : ℚ) : Interval :=
  let s : ℕ := 2^bits
  let n := Nat.sqrt (Nat.floor (r*(s:ℚ)^2))
  ⟨(n:ℚ)/(s:ℚ),((n:ℚ)+1)/(s:ℚ)⟩

set_option maxHeartbeats 800000 in
theorem sqrtPoint_contains (bits : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (sqrtPoint bits r).Contains (Real.sqrt (r:ℝ)) := by
  let s : ℕ := 2^bits
  let f := Nat.floor (r*(s:ℚ)^2)
  let n := Nat.sqrt f
  have s₀ : 0 < s := by unfold s; positivity
  have sq : (0:ℚ) ≤ r*(s:ℚ)^2 := mul_nonneg hr (sq_nonneg _)
  have Af : (f:ℚ) ≤ r*(s:ℚ)^2 := Nat.floor_le sq
  have Bf : r*(s:ℚ)^2 < (f:ℚ)+1 := Nat.lt_floor_add_one _
  have A : (f:ℝ) ≤ (r:ℝ)*(s:ℝ)^2 := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr Af
  have B : (r:ℝ)*(s:ℝ)^2 < (f:ℝ)+1 := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_one,Rat.cast_add] using
      (Rat.cast_lt (K := ℝ)).mpr Bf
  have l : (n:ℝ)^2 ≤ (f:ℝ) := by exact_mod_cast Nat.sqrt_le' f
  have u : (f:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by
    exact_mod_cast (show f+1 ≤ (n+1)^2 from Nat.succ_le_of_lt (Nat.lt_succ_sqrt' f))
  have sp : 0 < (s:ℝ) := by exact_mod_cast s₀
  have rp : 0 ≤ (r:ℝ) := Rat.cast_nonneg.mpr hr
  have W : (Real.sqrt (r:ℝ)*(s:ℝ))^2 = (r:ℝ)*(s:ℝ)^2 := by rw [mul_pow,Real.sq_sqrt rp]
  have L := (sq_le_sq₀ (Nat.cast_nonneg n) (mul_nonneg (Real.sqrt_nonneg _) sp.le)).mp
    ((l.trans A).trans_eq W.symm)
  have U := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) sp.le)
    (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)).mp (W.trans_lt (B.trans_le u))
  change ((↑((n:ℚ)/(s:ℚ))):ℝ) ≤ Real.sqrt (r:ℝ) ∧
    Real.sqrt (r:ℝ) ≤ (↑(((n:ℚ)+1)/(s:ℚ)):ℝ)
  push_cast
  exact ⟨(div_le_iff₀ sp).mpr L,(le_div_iff₀ sp).mpr U.le⟩

def Interval.sqrt (A : Interval) (bits : ℕ := 48) : Interval :=
  ⟨(sqrtPoint bits A.lower).lower,(sqrtPoint bits A.upper).upper⟩

theorem sqrt_contains {A : Interval} {x : ℝ} (hx : A.Contains x) (hp : 0 ≤ A.lower) (bits : ℕ) :
    (A.sqrt bits).Contains (Real.sqrt x) := by
  have up : 0 ≤ A.upper := Rat.cast_nonneg.mp ((Rat.cast_nonneg.mpr hp).trans (hx.1.trans hx.2))
  exact ⟨(sqrtPoint_contains bits hp).1.trans (Real.sqrt_le_sqrt hx.1),
    (Real.sqrt_le_sqrt hx.2).trans (sqrtPoint_contains bits up).2⟩

def dyadicUpper (bits : ℕ) (r : ℚ) : ℚ :=
  let s : ℕ := 2^bits
  (Int.ceil (r*(s:ℚ)):ℚ)/(s:ℚ)

theorem le_dyadicUpper (bits : ℕ) (r : ℚ) : r ≤ dyadicUpper bits r := by
  unfold dyadicUpper
  apply (le_div_iff₀ (by positivity)).mpr
  exact Int.le_ceil _

end GLZ.RationalIntervals
