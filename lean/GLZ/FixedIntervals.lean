module

public import GLZ.RationalIntervals

/-! Fixed-point intervals for the numerical proof. Each arithmetic
operation rounds outward using integer division. -/

@[expose] public section

namespace GLZ.FixedIntervals

def scale : ℤ := 2^48

theorem scale_pos : 0 < scale := by decide

private theorem scale_real_pos : 0 < (scale:ℝ) := by exact_mod_cast scale_pos

def lowerTick (n d : ℤ) : ℤ := n/d

def upperTick (n d : ℤ) : ℤ := n/d+1

theorem lowerTick_le {n d : ℤ} (hd : 0 < d) : (lowerTick n d:ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < (d:ℝ))).mpr
  change ((n/d:ℤ):ℝ)*(d:ℝ) ≤ (n:ℝ)
  exact_mod_cast Int.ediv_mul_le n hd.ne'

theorem le_upperTick {n d : ℤ} (hd : 0 < d) : (n:ℝ)/(d:ℝ) ≤ (upperTick n d:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < (d:ℝ))).mpr
  change (n:ℝ) ≤ ((n/d+1:ℤ):ℝ)*(d:ℝ)
  exact_mod_cast (Int.lt_ediv_add_one_mul_self n hd).le

structure Interval where
  lower : ℤ
  upper : ℤ

def Interval.Contains (A : Interval) (x : ℝ) : Prop :=
  (A.lower:ℝ)/(scale:ℝ) ≤ x ∧ x ≤ (A.upper:ℝ)/(scale:ℝ)

def Interval.asRational (A : Interval) : RationalIntervals.Interval :=
  ⟨(A.lower:ℚ)/(scale:ℚ),(A.upper:ℚ)/(scale:ℚ)⟩

theorem contains_asRational {A : Interval} {x : ℝ} :
    A.asRational.Contains x ↔ A.Contains x := by
  simp only [Interval.asRational,RationalIntervals.Interval.Contains,Interval.Contains,
    Rat.cast_div,Rat.cast_intCast]

def fromRational (Q : RationalIntervals.Interval) : Interval :=
  ⟨lowerTick (Q.lower.num*scale) Q.lower.den,upperTick (Q.upper.num*scale) Q.upper.den⟩

theorem fromRational_contains {Q : RationalIntervals.Interval} {x : ℝ} (h : Q.Contains x) :
    (fromRational Q).Contains x := by
  have p (q : ℚ) : 0 < (q.den:ℤ) := by exact_mod_cast Rat.den_pos q
  have l := lowerTick_le (n := Q.lower.num*scale) (p Q.lower)
  have u := le_upperTick (n := Q.upper.num*scale) (p Q.upper)
  have e (q : ℚ) : ((q.num*scale:ℤ):ℝ)/(q.den:ℝ)/scale = (q:ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp [scale_real_pos.ne'] <;> ring
  change (↑(lowerTick (Q.lower.num*scale) Q.lower.den):ℝ)/scale ≤ x ∧
    x ≤ (↑(upperTick (Q.upper.num*scale) Q.upper.den):ℝ)/scale
  have l' := div_le_div_of_nonneg_right l scale_real_pos.le
  have u' := div_le_div_of_nonneg_right u scale_real_pos.le
  rw [Int.cast_natCast,e] at l' u'
  exact ⟨l'.trans h.1,h.2.trans u'⟩

def point (n : ℤ) : Interval := ⟨n*scale,n*scale⟩

theorem point_contains (n : ℤ) : (point n).Contains (n:ℝ) := by
  unfold point Interval.Contains
  push_cast
  rw [mul_div_cancel_right₀ _ scale_real_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

def Interval.add (A B : Interval) : Interval := ⟨A.lower+B.lower,A.upper+B.upper⟩

theorem add_contains {A B : Interval} {x y : ℝ} (hA : A.Contains x) (hB : B.Contains y) :
    (A.add B).Contains (x+y) := by
  unfold Interval.Contains Interval.add at *
  push_cast
  simp only [add_div]
  exact ⟨add_le_add hA.1 hB.1,add_le_add hA.2 hB.2⟩

def Interval.sub (A B : Interval) : Interval := ⟨A.lower-B.upper,A.upper-B.lower⟩

theorem sub_contains {A B : Interval} {x y : ℝ} (hA : A.Contains x) (hB : B.Contains y) :
    (A.sub B).Contains (x-y) := by
  unfold Interval.Contains Interval.sub at *
  push_cast
  simp only [sub_div]
  exact ⟨sub_le_sub hA.1 hB.2,sub_le_sub hA.2 hB.1⟩

def Interval.neg (A : Interval) : Interval := ⟨-A.upper,-A.lower⟩

theorem neg_contains {A : Interval} {x : ℝ} (hA : A.Contains x) : A.neg.Contains (-x) := by
  unfold Interval.Contains Interval.neg at *
  push_cast
  simp only [neg_div]
  exact ⟨neg_le_neg hA.2,neg_le_neg hA.1⟩

def Interval.mul (A B : Interval) : Interval :=
  let a := A.lower*B.lower
  let b := A.lower*B.upper
  let c := A.upper*B.lower
  let d := A.upper*B.upper
  ⟨lowerTick (min (min a b) (min c d)) scale,upperTick (max (max a b) (max c d)) scale⟩

theorem mul_contains {A B : Interval} {x y : ℝ} (hA : A.Contains x) (hB : B.Contains y) :
    (A.mul B).Contains (x*y) := by
  let a := A.lower*B.lower
  let b := A.lower*B.upper
  let c := A.upper*B.lower
  let d := A.upper*B.upper
  let L := min (min a b) (min c d)
  let U := max (max a b) (max c d)
  have P := RationalIntervals.mul_contains (contains_asRational.mpr hA) (contains_asRational.mpr hB)
  change (↑(lowerTick L scale):ℝ)/scale ≤ x*y ∧ x*y ≤ (↑(upperTick U scale):ℝ)/scale
  have e (a b : ℤ) : (a:ℝ)/scale*((b:ℝ)/scale) = ((a*b:ℤ):ℝ)/scale/scale := by
    push_cast
    ring
  unfold RationalIntervals.Interval.Contains RationalIntervals.Interval.mul Interval.asRational at P
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,e] at P
  have l (u v : ℤ) : min ((u:ℝ)/scale/scale) ((v:ℝ)/scale/scale) = ((min u v:ℤ):ℝ)/scale/scale := by
    rcases le_total u v with h | h
    · have h' : (u:ℝ) ≤ (v:ℝ) := by exact_mod_cast h
      rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right h' scale_real_pos.le) scale_real_pos.le)]
    · have h' : (v:ℝ) ≤ (u:ℝ) := by exact_mod_cast h
      rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right h' scale_real_pos.le) scale_real_pos.le)]
  have u (u v : ℤ) : max ((u:ℝ)/scale/scale) ((v:ℝ)/scale/scale) = ((max u v:ℤ):ℝ)/scale/scale := by
    rcases le_total u v with h | h
    · have h' : (u:ℝ) ≤ (v:ℝ) := by exact_mod_cast h
      rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right h' scale_real_pos.le) scale_real_pos.le)]
    · have h' : (v:ℝ) ≤ (u:ℝ) := by exact_mod_cast h
      rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right h' scale_real_pos.le) scale_real_pos.le)]
  simp only [l,u] at P
  exact ⟨(div_le_div_of_nonneg_right (lowerTick_le scale_pos) scale_real_pos.le).trans P.1,
    P.2.trans (div_le_div_of_nonneg_right (le_upperTick scale_pos) scale_real_pos.le)⟩

def Interval.inv (A : Interval) : Interval :=
  ⟨lowerTick (scale^2) A.upper,upperTick (scale^2) A.lower⟩

theorem inv_contains {A : Interval} {x : ℝ} (h : A.Contains x) (hp : 0 < A.lower) :
    A.inv.Contains x⁻¹ := by
  have lp : 0 < (A.lower:ℝ) := by exact_mod_cast hp
  have l := div_pos lp scale_real_pos
  have xp := l.trans_le h.1
  have u := xp.trans_le h.2
  have up : 0 < A.upper := by
    have P := (lt_div_iff₀ scale_real_pos).mp u
    exact_mod_cast (by simpa only [zero_mul] using P : 0 < (A.upper:ℝ))
  have e (a : ℤ) : ((scale^2:ℤ):ℝ)/(a:ℝ)/scale = ((a:ℝ)/scale)⁻¹ := by
    rw [inv_div]
    push_cast
    field_simp [scale_real_pos.ne'] <;> ring
  unfold Interval.inv Interval.Contains
  refine ⟨?_,?_⟩
  · have v := div_le_div_of_nonneg_right (lowerTick_le (n := scale^2) up) scale_real_pos.le
    rw [e] at v
    exact v.trans ((inv_le_inv₀ u xp).mpr h.2)
  · have v := div_le_div_of_nonneg_right (le_upperTick (n := scale^2) hp) scale_real_pos.le
    rw [e] at v
    exact ((inv_le_inv₀ xp l).mpr h.1).trans v

def Interval.div (A B : Interval) : Interval := A.mul B.inv

theorem div_contains {A B : Interval} {x y : ℝ} (hx : A.Contains x) (hy : B.Contains y)
    (hp : 0 < B.lower) : (A.div B).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact mul_contains hx (inv_contains hy hp)

def rootTick (a : ℤ) : ℤ := (Nat.sqrt (a*scale).toNat : ℤ)

def Interval.sqrt (A : Interval) : Interval := ⟨rootTick A.lower,rootTick A.upper+1⟩

private theorem rootTick_bounds {a : ℤ} (ha : 0 ≤ a) :
    (rootTick a:ℝ)/scale ≤ Real.sqrt ((a:ℝ)/scale) ∧
      Real.sqrt ((a:ℝ)/scale) ≤ ((rootTick a:ℝ)+1)/scale := by
  let n := (a*scale).toNat
  let k := Nat.sqrt n
  have w : (n:ℝ) = (a:ℝ)*(scale:ℝ) := by
    have N : (n:ℤ) = a*scale := Int.toNat_of_nonneg (mul_nonneg ha scale_pos.le)
    exact_mod_cast N
  have l : (k:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have u : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have ap : 0 ≤ (a:ℝ)/scale := div_nonneg (by exact_mod_cast ha) scale_real_pos.le
  have v : (Real.sqrt ((a:ℝ)/scale)*scale)^2 = (n:ℝ) := by
    rw [mul_pow,Real.sq_sqrt ap,w]
    field_simp [scale_real_pos.ne']
  have sP := mul_nonneg (Real.sqrt_nonneg ((a:ℝ)/scale)) scale_real_pos.le
  change (k:ℝ)/scale ≤ _ ∧ _ ≤ ((k:ℝ)+1)/scale
  exact ⟨(div_le_iff₀ scale_real_pos).mpr ((sq_le_sq₀ (by positivity) sP).mp (l.trans_eq v.symm)),
    (le_div_iff₀ scale_real_pos).mpr ((sq_le_sq₀ sP (by positivity)).mp (v.le.trans u))⟩

theorem sqrt_contains {A : Interval} {x : ℝ} (hx : A.Contains x) (ha : 0 ≤ A.lower) :
    A.sqrt.Contains (Real.sqrt x) := by
  have p : (A.lower:ℝ) ≤ (A.upper:ℝ) :=
    (div_le_div_iff_of_pos_right scale_real_pos).mp (hx.1.trans hx.2)
  have u : 0 ≤ A.upper := ha.trans (by exact_mod_cast p)
  unfold Interval.sqrt Interval.Contains
  push_cast
  exact ⟨(rootTick_bounds ha).1.trans (Real.sqrt_le_sqrt hx.1),
    (Real.sqrt_le_sqrt hx.2).trans (rootTick_bounds u).2⟩

def Interval.absUpper (A : Interval) : ℤ := max |A.lower| |A.upper|

theorem abs_le_absUpper {A : Interval} {x : ℝ} (hx : A.Contains x) :
    |x| ≤ (A.absUpper:ℝ)/(scale:ℝ) := by
  have h := RationalIntervals.abs_le_absUpper (contains_asRational.mpr hx)
  unfold RationalIntervals.Interval.absUpper Interval.asRational at h
  simp only [Rat.cast_max,Rat.cast_abs,Rat.cast_div,Rat.cast_intCast,abs_div,
    abs_of_pos scale_real_pos] at h
  unfold Interval.absUpper
  push_cast
  rcases le_total |(A.lower:ℝ)| |(A.upper:ℝ)| with b | b
  · rw [max_eq_right b]
    exact h.trans_eq (max_eq_right (div_le_div_of_nonneg_right b scale_real_pos.le))
  · rw [max_eq_left b]
    exact h.trans_eq (max_eq_left (div_le_div_of_nonneg_right b scale_real_pos.le))

end GLZ.FixedIntervals
