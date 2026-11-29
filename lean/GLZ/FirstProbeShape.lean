module

public import GLZ.NegativeRadii
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Explicit estimates for the positive integer nodes either side of the
dominant node at r_j=exp(-N/j)/K. All estimates apply at the threshold 4j²≤N. -/

@[expose] public section

namespace GLZ.FirstProbe

open Real Finset

noncomputable def phi (u : ℝ) := u-1-log u

theorem phi_right {u : ℝ} (hu : 1 ≤ u) : (u-1)^2/(2*u) ≤ phi u := by
  have up : 0 < u := by linarith
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hu)
  rw [Real.sinh_log up] at h
  rw [div_le_iff₀ (show 0 < 2*u by positivity)]
  unfold phi
  nlinarith [mul_le_mul_of_nonneg_right h up.le,mul_inv_cancel₀ up.ne']

theorem phi_left {u : ℝ} (hp : 0 < u) (hu : u ≤ 1) : (u-1)^2/2 ≤ phi u := by
  let t := (1-u)/(1+u)
  have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) (by positivity)
  have tl : t < 1 := (div_lt_one (by positivity : 0 < 1+u)).mpr (by linarith)
  have h := sum_range_le_log_div tp tl 1
  norm_num only [sum_range_one,Nat.mul_zero,Nat.zero_add,Nat.cast_one,mul_zero,zero_add,pow_one,div_one] at h
  have ratio : (1+t)/(1-t) = u⁻¹ := by
    dsimp [t]
    field_simp [hp.ne', show 1+u ≠ 0 by linarith]
    ring
  rw [ratio,log_inv] at h
  change (1-u)/(1+u) ≤ _ at h
  rw [div_le_iff₀ (show 0<1+u by positivity)] at h
  have p : (u-1)^2/(1+u) ≤ phi u := by
    rw [div_le_iff₀ (show 0 < 1+u by positivity)]
    unfold phi
    nlinarith
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith : 1+u ≤ 2)).trans p

theorem near_left {n j l : ℝ} (hj : 0 < j) (hl : 0 < l) (h : l ≤ j) (hn : 4*j^2 ≤ n) :
    2*(j-l)^2 ≤ n*phi (l/j) := by
  have v := phi_left (div_pos hl hj) ((div_le_one hj).mpr h)
  have pn := (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans v
  have q : 2*(j-l)^2 = (4*j^2)*((l/j-1)^2/2) := by field_simp; ring
  exact q ▸ (mul_le_mul_of_nonneg_left v (by positivity)).trans (mul_le_mul_of_nonneg_right hn pn)

theorem right_decay {n j d : ℝ} (hj : 1 ≤ j) (hd : 1 ≤ d) (hn : 4*j^2 ≤ n) (hb : 400 ≤ n) :
    (8/5)*d ≤ n*phi ((j+d)/j) := by
  have jp : 0 < j := by linarith
  have dp : 0 < d := by linarith
  have lp : 0 < j+d := by linarith
  have n0 : (16/5)*j*(j+1) ≤ n := by
    by_cases h : 4 ≤ j
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) jp.le]
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 4-j) (show 0 ≤ 4+j by positivity)]
  have L : j+d ≤ (j+1)*d := by nlinarith [mul_nonneg jp.le (sub_nonneg.mpr hd)]
  have h : 8/5 ≤ n*d/(2*j*(j+d)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right n0 dp.le,mul_le_mul_of_nonneg_left L jp.le]
  have eq : (n*d/(2*j*(j+d)))*d = n*((((j+d)/j-1)^2)/(2*((j+d)/j))) := by field_simp; ring
  have PH := phi_right ((one_le_div jp).mpr (by linarith : j ≤ j+d))
  exact (mul_le_mul_of_nonneg_right h dp.le).trans (eq ▸ mul_le_mul_of_nonneg_left PH (by linarith))

theorem radius_bounds {N j : ℕ} (hN : 400 ≤ N) (hj : 1 ≤ j) (hs : 4*j^2 ≤ N)
    {a : ℝ} (ha : 1 ≤ a) :
    let r := NegativeClock.small N a j
    0 < r ∧ ((j:ℝ)*r < 1/10000) ∧ (40:ℝ) ≤ (N:ℝ)/j ∧ r*exp (1+r) < 1 := by
  let J : ℝ := j
  let H : ℝ := (N:ℝ)/j
  let r := NegativeClock.small N a j
  have jp : 1 ≤ J := by dsimp [J]; exact_mod_cast hj
  have jpos : 0 < J := by linarith
  have n4 : 4*J^2 ≤ N := by dsimp [J]; exact_mod_cast hs
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have j4 : 4*J ≤ H := (le_div_iff₀ jpos).mpr (by nlinarith)
  have h40 : 40 ≤ H := by
    by_cases t : 10 ≤ J
    · linarith
    · apply (le_div_iff₀ jpos).mpr; linarith
  have kp := NegativeClock.normalizer_ge_one ha
  have rp : 0 < r := div_pos (exp_pos _) (by linarith)
  have re : r ≤ (exp H)⁻¹ := by
    dsimp only [r,NegativeClock.small,H]
    rw [neg_div,exp_neg]
    exact div_le_self (inv_pos.mpr (exp_pos _)).le kp
  have e := Real.pow_div_factorial_le_exp H (by linarith) 4
  norm_num at e
  have hsquare : 1600 ≤ H^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ H-40) (by linarith : 0 ≤ H+40)]
  have cube : 64000 ≤ H^3 := by nlinarith [mul_le_mul_of_nonneg_right hsquare (by linarith : 0 ≤ H)]
  have jr : J*r < 1/10000 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left re jpos.le)
    rw [← div_eq_mul_inv,div_lt_iff₀ (exp_pos H)]
    nlinarith [mul_le_mul_of_nonneg_right cube (by linarith : 0 ≤ H)]
  have r1 : r < 1/10000 := by nlinarith [mul_le_mul_of_nonneg_right jp rp.le]
  have ex : exp (1+r) ≤ (exp 1)^2 := by
    rw [sq,← exp_add]
    apply exp_le_exp.mpr
    linarith
  have eb : (exp 1)^2 < 9 := by
    have p : 0 < 3-exp 1 := by linarith [exp_one_lt_d9]
    nlinarith [mul_pos p (show 0 < 3+exp 1 by positivity)]
  refine ⟨rp,jr,h40,?_⟩
  change r*exp (1+r)<1
  nlinarith [mul_le_mul_of_nonneg_left (ex.trans eb.le) rp.le]

/-- The sum of the exponential majorants at one node, including its first moment. -/
noncomputable def envelope (n j l r : ℝ) : ℝ :=
  exp (l*r) * (1+2*(max j l+l*r)/n)

private theorem envelope_le_exp {n j l r d : ℝ} (hn : 400 ≤ n) (hj : 1 ≤ j)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hjr : j*r ≤ 1/10000)
    (h40 : 40 ≤ n/j) (hd : 0 ≤ d) (hld : l ≤ j+d) :
    envelope n j l r ≤ exp (1/16+d/100) := by
  have np : 0 < n := by linarith
  have jp : 0 < j := by linarith
  have r0 : r ≤ 1/10000 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj) hr]
  have l0 : l*r ≤ (1+d)/10000 := by
    have h := mul_le_mul_of_nonneg_right hld hr
    nlinarith [mul_le_mul_of_nonneg_left r0 hd]
  have j0 : 2*j/n ≤ 1/20 := by
    have h := (le_div_iff₀ jp).mp h40
    apply (div_le_iff₀ np).mpr
    linarith
  have dl : 2*(d+l*r)/n ≤ (d+l*r)/200 := by
    apply (div_le_iff₀ np).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ d+l*r by positivity)]
  have maxBound : max j l ≤ j+d := max_le (by linarith) hld
  have e : 2*(max j l+l*r)/n ≤ 1/20+(d+l*r)/200 := by
    calc _ ≤ 2*(j+d+l*r)/n := by gcongr
         _ = 2*j/n + 2*(d+l*r)/n := by ring
         _ ≤ _ := add_le_add j0 dl
  unfold envelope
  calc
    _ ≤ exp (l*r)*exp (2*(max j l+l*r)/n) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (2*(max j l+l*r)/n)]) (exp_pos _).le
    _ = exp (l*r+2*(max j l+l*r)/n) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)

private theorem exp_sixteenth : exp (1/16 : ℝ) ≤ 16/15 := by
  exact (exp_bound_div_one_sub_of_interval (x := (1:ℝ)/16) (by norm_num) (by norm_num)).trans
    (by norm_num)

private theorem exp_decay : exp (-(3/2 : ℝ)) ≤ 23/100 := by
  have h := sum_le_exp_of_nonneg (x := (3:ℝ)/2) (by norm_num) 5
  norm_num [sum_range_succ, Nat.factorial] at h
  rw [exp_neg, inv_eq_one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)

/-- Off the central integer, the whole row is dominated by a geometric tail
on either side. The rate and the prefactor are independent of the parameter. -/
theorem profile_bound {N j l : ℕ} (hN : 400 ≤ N) (hj : 1 ≤ j) (hl : 1 ≤ l)
    (hs : 4*j^2 ≤ N) (hne : l ≠ j) {r : ℝ} (hr : 0 ≤ r)
    (hjr : (j:ℝ)*r ≤ 1/10000) (h40 : 40 ≤ (N:ℝ)/j) :
    sqrt ((j:ℝ)/l)*exp (-(N:ℝ)*phi ((l:ℝ)/j))*envelope N j l r ≤
      (16/15)*(23/100:ℝ)^(if l < j then j-l else l-j) := by
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have lp : (1:ℝ) ≤ l := by exact_mod_cast hl
  have n4 : 4*(j:ℝ)^2 ≤ N := by exact_mod_cast hs
  have jpos : 0 < (j:ℝ) := by linarith
  have lpos : 0 < (l:ℝ) := by linarith
  have decay (d : ℕ) : exp (-(3/2:ℝ)*(d:ℝ)) ≤ (23/100:ℝ)^d := by
    rw [mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_decay _
  by_cases h : l < j
  · let d := j-l
    have dp : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
    have de : (d:ℝ) = (j:ℝ)-l := Nat.cast_sub h.le
    have le : (l:ℝ) ≤ j := by exact_mod_cast h.le
    have rat : (j:ℝ)/l ≤ 1+d := by
      apply (div_le_iff₀ lpos).mpr
      nlinarith [mul_nonneg (show 0 ≤ (d:ℝ) by linarith) (sub_nonneg.mpr lp)]
    have sqr : sqrt ((j:ℝ)/l) ≤ exp ((d:ℝ)/2) := by
      apply (le_trans ((sqrt_le_iff).mpr ⟨by linarith, ?_⟩))
        (show 1+(d:ℝ)/2 ≤ exp ((d:ℝ)/2) by linarith [add_one_le_exp ((d:ℝ)/2)])
      nlinarith [sq_nonneg ((d:ℝ)/2)]
    have ph := near_left jpos lpos le n4
    have en := envelope_le_exp n400 jp lpos.le hr hjr h40 (d := 0) (by norm_num) (by linarith)
    rw [ite_eq_left h]
    calc
      _ ≤ exp ((d:ℝ)/2)*exp (-(N:ℝ)*phi ((l:ℝ)/j))*exp (1/16) := by
        apply mul_le_mul _ (by simpa using en) (by unfold envelope; positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right sqr (exp_pos _).le
      _ = exp (1/16)*exp ((d:ℝ)/2-(N:ℝ)*phi ((l:ℝ)/j)) := by
        rw [show (d:ℝ)/2-(N:ℝ)*phi ((l:ℝ)/j) = (d:ℝ)/2+(-(N:ℝ)*phi ((l:ℝ)/j)) by ring,
          exp_add, mul_comm (exp (1/16))]
      _ ≤ exp (1/16)*exp (-(3/2:ℝ)*(d:ℝ)) := by
        apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (exp_pos _).le
        nlinarith [mul_nonneg (sub_nonneg.mpr dp) (show 0 ≤ (d:ℝ) by linarith)]
      _ ≤ _ := mul_le_mul exp_sixteenth (decay d) (exp_pos _).le (by norm_num)
  · have hlt : j < l := by omega
    let d := l-j
    have dp : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
    have de : (d:ℝ) = (l:ℝ)-j := Nat.cast_sub hlt.le
    have lde : (l:ℝ) = j+d := by linarith
    have sqr : sqrt ((j:ℝ)/l) ≤ 1 := sqrt_le_one.mpr ((div_le_one lpos).mpr (by linarith))
    have ph := right_decay jp dp n4 n400
    rw [← lde] at ph
    have en := envelope_le_exp n400 jp lpos.le hr hjr h40 (by linarith : 0 ≤ (d:ℝ)) lde.le
    rw [ite_eq_right h]
    calc
      _ ≤ (1*exp (-(N:ℝ)*phi ((l:ℝ)/j)))*exp (1/16+(d:ℝ)/100) := by
        apply mul_le_mul _ en (by unfold envelope; positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right sqr (exp_pos _).le
      _ = exp (1/16)*exp (-(N:ℝ)*phi ((l:ℝ)/j)+(d:ℝ)/100) := by
        rw [one_mul,exp_add (1/16),mul_left_comm,← exp_add]
      _ ≤ exp (1/16)*exp (-(3/2:ℝ)*(d:ℝ)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (exp_pos _).le
      _ ≤ _ := mul_le_mul exp_sixteenth (decay d) (exp_pos _).le (by norm_num)

end GLZ.FirstProbe
