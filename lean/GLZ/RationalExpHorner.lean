module

public import GLZ.RationalExpEnclosure

/-! A fixed-point exponential enclosure for kernel evaluation.
The accumulator is an integer, and every rounding error is included
in the proof of the resulting rational interval. -/

@[expose] public section

namespace GLZ.RationalIntervals

open Finset

def ticks : ℤ := 2^52

def expTickStep (a b : ℤ) (n : ℕ) (r : ℤ) : ℤ :=
  ticks+(a*r)/(b*(n+1))

def expTickHorner (a b : ℤ) : ℕ → ℤ → ℤ
  | 0, r => r
  | n+1, r => expTickHorner a b n (expTickStep a b n r)

private theorem expTickStep_error {a b r : ℤ} (hb : 0 < b) (n : ℕ) :
    |(expTickStep a b n r:ℝ)/(ticks:ℝ)-
      (1+((a:ℝ)/(b:ℝ))/((n:ℝ)+1)*((r:ℝ)/(ticks:ℝ)))| ≤ 1/(ticks:ℝ) := by
  let d : ℤ := b*(n+1)
  let y : ℤ := a*r
  have dp : 0 < d := mul_pos hb (by positivity)
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  have sp : 0 < (ticks:ℝ) := by norm_num [ticks]
  have L : ((y/d:ℤ):ℝ)*(d:ℝ) ≤ (y:ℝ) := by
    exact_mod_cast Int.ediv_mul_le y dp.ne'
  have U : (y:ℝ) < (((y/d:ℤ):ℝ)+1)*(d:ℝ) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self y dp
  have z : |((y/d:ℤ):ℝ)-(y:ℝ)/(d:ℝ)| ≤ 1 := by
    have L' := (le_div_iff₀ dr).mpr L
    have U' := (div_lt_iff₀ dr).mpr U
    exact abs_le.mpr ⟨by linarith only [U'],by linarith only [L']⟩
  rw [show (expTickStep a b n r:ℝ)/(ticks:ℝ)-
      (1+((a:ℝ)/(b:ℝ))/((n:ℝ)+1)*((r:ℝ)/(ticks:ℝ))) =
      (((y/d:ℤ):ℝ)-(y:ℝ)/(d:ℝ))/(ticks:ℝ) by
    unfold expTickStep
    change (↑(ticks+y/d):ℝ)/(ticks:ℝ)-_ = _
    rw [Int.cast_add]
    have E : (y:ℝ)/(d:ℝ) = ((a:ℝ)/(b:ℝ))/((n:ℝ)+1)*(r:ℝ) := by
      unfold y d
      push_cast
      rw [div_div,div_mul_eq_mul_div]
    rw [E]
    field_simp <;> ring]
  rw [abs_div,abs_of_pos sp]
  exact div_le_div_of_nonneg_right z sp.le

private theorem expTickHorner_error {a b : ℤ} (hb : 0 < b)
    (ha : |(a:ℝ)/(b:ℝ)| ≤ 3/4) (n : ℕ) {r : ℤ} {R : ℝ}
    (hR : |(r:ℝ)/(ticks:ℝ)-R| ≤ 4/(ticks:ℝ)) :
    |(expTickHorner a b n r:ℝ)/(ticks:ℝ)-Real.expNear n ((a:ℝ)/(b:ℝ)) R| ≤
      4/(ticks:ℝ) := by
  induction n generalizing r R with
  | zero => simpa only [expTickHorner,Real.expNear_zero] using hR
  | succ n IH =>
    rw [expTickHorner,Real.expNear_succ]
    apply IH
    let u := ((a:ℝ)/(b:ℝ))/((n:ℝ)+1)
    let s := (expTickStep a b n r:ℝ)/(ticks:ℝ)
    have sp : 0 < (ticks:ℝ) := by norm_num [ticks]
    have du : |u| ≤ 3/4 := by
      have H : (1:ℝ) ≤ (n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
      unfold u
      rw [abs_div,abs_of_nonneg (zero_le_one.trans H)]
      exact (div_le_self (abs_nonneg _) H).trans ha
    change |s-(1+u*R)| ≤ _
    calc
      _ ≤ |s-(1+u*((r:ℝ)/(ticks:ℝ)))|+|1+u*((r:ℝ)/(ticks:ℝ))-(1+u*R)| :=
        abs_sub_le _ _ _
      _ ≤ 1/(ticks:ℝ)+((3/4)*(4/(ticks:ℝ))) := by
        apply add_le_add (expTickStep_error hb n)
        rw [show 1+u*((r:ℝ)/(ticks:ℝ))-(1+u*R) = u*((r:ℝ)/(ticks:ℝ)-R) by ring,
          abs_mul]
        exact mul_le_mul du hR (abs_nonneg _) (by norm_num)
      _ = _ := by ring

def expHornerCenter (q : ℚ) : ℚ :=
  (expTickHorner q.num (4*(q.den:ℤ)) 13 ticks:ℚ)/(ticks:ℚ)

private theorem expHornerCenter_error {q : ℚ} (hq : |q| ≤ 3) :
    |(expHornerCenter q:ℝ)-Real.exp ((q:ℝ)/4)| ≤ 1/1000000000000 := by
  let u := (q:ℝ)/4
  have ua : |u| ≤ 3/4 := by
    have h : |(q:ℝ)| ≤ 3 := by exact_mod_cast hq
    unfold u
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith
  have b : 0 < (4*(q.den:ℤ)) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 4) (Rat.den_pos q)
  have U : (q.num:ℝ)/((4*(q.den:ℤ):ℤ):ℝ) = u := by
    unfold u
    rw [Rat.cast_def]
    push_cast
    ring
  have sp : 0 < (ticks:ℝ) := by norm_num [ticks]
  have start : |(ticks:ℝ)/(ticks:ℝ)-(1:ℝ)| ≤ 4/(ticks:ℝ) := by
    rw [div_self sp.ne',sub_self,abs_zero]
    positivity
  have H := expTickHorner_error b (by rwa [U]) 13 start
  rw [U] at H
  have C : |(expHornerCenter q:ℝ)-Real.expNear 13 u 1| ≤ 4/(ticks:ℝ) := by
    simpa only [expHornerCenter,Rat.cast_div,Rat.cast_intCast] using H
  have hNear : Real.expNear 13 u 1 = ∑ k ∈ range 14, u^k/(k.factorial:ℝ) := by
    rw [Real.expNear,mul_one]
    symm
    exact sum_range_succ (fun k : ℕ => u^k/(k.factorial:ℝ)) 13
  have T := Real.exp_bound (x := u) (n := 14) (ua.trans (by norm_num)) (by norm_num)
  rw [← hNear,abs_sub_comm] at T
  have taylor : |Real.expNear 13 u 1-Real.exp u| ≤ (1/2000000000000:ℝ) := by
    apply T.trans
    have h : |u|^14 ≤ (3/4:ℝ)^14 := pow_le_pow_left₀ (abs_nonneg _) ua 14
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (by norm_num [Nat.factorial])
  exact (abs_sub_le _ (Real.expNear 13 u 1) _).trans
    ((add_le_add C taylor).trans (by norm_num [ticks]))

def expHornerBound (q : ℚ) : Interval :=
  let r := expHornerCenter q
  ⟨(max 0 (r-1/1000000000000))^4,(max 0 (r+1/1000000000000))^4⟩

theorem expHornerBound_contains {q : ℚ} (hq : |q| ≤ 3) :
    (expHornerBound q).Contains (Real.exp (q:ℝ)) := by
  let u := (q:ℝ)/4
  let r := (expHornerCenter q:ℝ)
  have H : |r-Real.exp u| ≤ 1/1000000000000 := expHornerCenter_error hq
  have L : max (0:ℝ) (r-1/1000000000000) ≤ Real.exp u :=
    max_le (Real.exp_pos _).le (by linarith only [(abs_le.mp H).2])
  have U : Real.exp u ≤ max (0:ℝ) (r+1/1000000000000) :=
    (show Real.exp u ≤ r+1/1000000000000 by linarith only [(abs_le.mp H).1]).trans
      (le_max_right _ _)
  have E : Real.exp (q:ℝ) = (Real.exp u)^4 := by
    rw [← Real.exp_nat_mul u 4]
    congr 1
    unfold u
    push_cast
    ring
  unfold Interval.Contains expHornerBound
  push_cast
  rw [E]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) L 4,pow_le_pow_left₀ (Real.exp_pos _).le U 4⟩

def expIntegerCenter (a b : ℤ) : ℤ := expTickHorner a (4*b) 13 ticks

def expIntegerLower (a b : ℤ) : ℤ := (max 0 (expIntegerCenter a b-4504))^4

def expIntegerUpper (a b : ℤ) : ℤ := (max 0 (expIntegerCenter a b+4504))^4

/-- Endpoints with the common denominator `ticks^4`. Working with the
numerators avoids repeated rational reduction in the mesh checker. -/
theorem expIntegerBounds {a b : ℤ} (hb : 0 < b) (ha : |a| ≤ 3*b) :
    (expIntegerLower a b:ℝ)/(ticks:ℝ)^4 ≤ Real.exp ((a:ℝ)/b) ∧
      Real.exp ((a:ℝ)/b) ≤ (expIntegerUpper a b:ℝ)/(ticks:ℝ)^4 := by
  let u := (a:ℝ)/((4*b:ℤ):ℝ)
  let R := (expIntegerCenter a b:ℝ)/(ticks:ℝ)
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have u₀ : |u| ≤ 3/4 := by
    unfold u
    push_cast
    rw [abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)*(b:ℝ))]
    apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)*(b:ℝ))).mpr
    have h : |(a:ℝ)| ≤ 3*(b:ℝ) := by exact_mod_cast ha
    linarith only [h]
  have tp : 0 < (ticks:ℝ) := by norm_num [ticks]
  have start : |(ticks:ℝ)/(ticks:ℝ)-(1:ℝ)| ≤ 4/(ticks:ℝ) := by
    rw [div_self tp.ne',sub_self,abs_zero]
    positivity
  have d : |R-Real.expNear 13 u 1| ≤ 4/(ticks:ℝ) :=
    expTickHorner_error (mul_pos (by decide) hb) u₀ 13 start
  have hNear : Real.expNear 13 u 1 = ∑ k ∈ range 14, u^k/(k.factorial:ℝ) := by
    rw [Real.expNear,mul_one]
    symm
    exact sum_range_succ (fun k : ℕ => u^k/(k.factorial:ℝ)) 13
  have T := Real.exp_bound (x := u) (n := 14) (u₀.trans (by norm_num)) (by norm_num)
  rw [← hNear,abs_sub_comm] at T
  have e : |R-Real.exp u| ≤ 4504/(ticks:ℝ) := by
    have h : |u|^14 ≤ (3/4:ℝ)^14 := pow_le_pow_left₀ (abs_nonneg _) u₀ 14
    have X := T.trans (mul_le_mul_of_nonneg_right h (by positivity))
    exact (abs_sub_le _ (Real.expNear 13 u 1) _).trans
      ((add_le_add d X).trans (by norm_num [ticks,Nat.factorial]))
  have P : 0 < Real.exp u := Real.exp_pos _
  have low : max (0:ℝ) (R-4504/ticks) ≤ Real.exp u :=
    max_le P.le (by linarith only [(abs_le.mp e).2])
  have upp : Real.exp u ≤ max (0:ℝ) (R+4504/ticks) :=
    (show Real.exp u ≤ R+4504/ticks by linarith only [(abs_le.mp e).1]).trans (le_max_right _ _)
  have E : Real.exp ((a:ℝ)/b) = (Real.exp u)^4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold u
    push_cast
    field_simp
  have M (z : ℤ) : ((max 0 z:ℤ):ℝ)/(ticks:ℝ) = max 0 ((z:ℝ)/(ticks:ℝ)) := by
    rcases le_total 0 z with hz | hz
    · rw [max_eq_right hz,max_eq_right (by positivity : 0 ≤ (z:ℝ)/(ticks:ℝ))]
    · have h : (z:ℝ) ≤ 0 := by exact_mod_cast hz
      rw [max_eq_left hz,max_eq_left (div_nonpos_of_nonpos_of_nonneg h tp.le),Int.cast_zero,zero_div]
  rw [E]
  constructor
  · unfold expIntegerLower
    push_cast only [Int.cast_pow]
    rw [← div_pow,M]
    push_cast only [Int.cast_sub,Int.cast_ofNat]
    rw [sub_div]
    exact pow_le_pow_left₀ (le_max_left _ _) low 4
  · unfold expIntegerUpper
    push_cast only [Int.cast_pow]
    rw [← div_pow,M]
    push_cast only [Int.cast_add,Int.cast_ofNat]
    rw [add_div]
    exact pow_le_pow_left₀ P.le upp 4

end GLZ.RationalIntervals
