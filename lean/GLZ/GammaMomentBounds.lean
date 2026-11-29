module

public import GLZ.GammaUnitMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The normalized Gamma moments are convex in their exponent.
The integer recurrence then gives uniform rational bounds on the
fractional moments needed in the turning-point error estimates. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set Filter MeasureTheory

theorem unitMoment_convexOn {m : ℝ} (hm : 0 < m) :
    ConvexOn ℝ (Ioi (-m)) (unitMoment m) := by
  refine ⟨convex_Ioi _,?_⟩
  intro p hp q hq a b ha hb hsum
  have pp : 0 < m+p := by
    have h : -m < p := hp
    linarith
  have pq : 0 < m+q := by
    have h : -m < q := hq
    linarith
  have pr : 0 < m+(a*p+b*q) := by
    rw [show m+(a*p+b*q) = a*(m+p)+b*(m+q) by linear_combination -m*hsum]
    rcases lt_or_eq_of_le ha with ap | ae
    · exact add_pos_of_pos_of_nonneg (mul_pos ap pp) (mul_nonneg hb pq.le)
    · have bp : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha pp.le) (mul_pos bp pq)
  let F (p t : ℝ) := density m t*(t/m)^p
  have ip : IntegrableOn (F p) (Ioi 0) := unit_power_integrable hm pp
  have iq : IntegrableOn (F q) (Ioi 0) := unit_power_integrable hm pq
  have ir : IntegrableOn (F (a*p+b*q)) (Ioi 0) := unit_power_integrable hm pr
  have iu : IntegrableOn (fun t => a*F p t+b*F q t) (Ioi 0) :=
    (ip.const_mul a).add (iq.const_mul b)
  have E : (∫ t in Ioi (0:ℝ), F (a*p+b*q) t) ≤
      ∫ t in Ioi (0:ℝ), a*F p t+b*F q t := by
    apply integral_mono_ae ir iu
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi]
      with t (ht : 0 < t)
    let U := t/m
    have up : 0 < U := div_pos ht hm
    have L := convexOn_exp.2 (mem_univ (Real.log U*p)) (mem_univ (Real.log U*q)) ha hb hsum
    have K : U^(a*p+b*q) ≤ a*U^p+b*U^q := by
      simp only [Real.rpow_def_of_pos up]
      change Real.exp (a*(Real.log U*p)+b*(Real.log U*q)) ≤ _ at L
      rwa [show a*(Real.log U*p)+b*(Real.log U*q) = Real.log U*(a*p+b*q) by ring] at L
    have H := mul_le_mul_of_nonneg_left K (density_nonneg hm ht)
    unfold F
    exact H.trans_eq (by unfold U; ring)
  rw [integral_add (ip.const_mul a) (iq.const_mul b),integral_const_mul,integral_const_mul] at E
  unfold F at E
  rw [integral_unit_power hm pr,integral_unit_power hm pp,integral_unit_power hm pq] at E
  exact E

theorem unitMoment_le_one {m p : ℝ} (hm : 0 < m) (hp : p ∈ Icc (0:ℝ) 1) :
    unitMoment m p ≤ 1 := by
  have hv : (0:ℝ) ∈ Ioi (-m) := by simpa only [mem_Ioi,neg_lt_zero] using hm
  have hw : (1:ℝ) ∈ Ioi (-m) := by change -m < 1; linarith
  have E := (unitMoment_convexOn hm).2 hv hw (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,unitMoment_zero hm,unitMoment_one hm] at E
  linarith only [E]

private theorem unitMoment_backward {m a : ℝ} (hm : 0 < m) (hp : a < m) :
    unitMoment m (-a) = (m/(m-a))*unitMoment m (1-a) := by
  have E := unitMoment_recurrence hm (p := -a) (by linarith)
  rw [show -a+1 = 1-a by ring,show m+(-a) = m-a by ring] at E
  rw [E]
  have nz := (sub_pos.mpr hp).ne'
  field_simp [hm.ne',nz]

theorem unitMoment_neg_three_le {m : ℝ} (hm : 401 ≤ m) :
    unitMoment m (-3) ≤ 103/100 := by
  have mp : 0 < m := by linarith
  have hz : 0 < m-3 := by linarith
  have a := unitMoment_backward mp (a := 3) (by linarith)
  have b := unitMoment_backward mp (a := 2) (by linarith)
  have c := unitMoment_backward mp (a := 1) (by linarith)
  norm_num only [show (1-3:ℝ) = -2 by norm_num,show (1-2:ℝ) = -1 by norm_num,
    sub_self,unitMoment_zero mp,mul_one] at a b c
  have R : m/(m-3) ≤ 401/398 := by
    apply (div_le_iff₀ hz).mpr
    linarith
  have M (x : ℝ) (hx : x ≤ 3) : m/(m-x) ≤ 401/398 := ((div_le_div_of_nonneg_left mp.le hz
    (by linarith only [hx])).trans R)
  have mp₁ : 0 ≤ m/(m-1) := div_nonneg mp.le (by linarith)
  have mp₂ : 0 ≤ m/(m-2) := div_nonneg mp.le (by linarith)
  rw [a,b,c]
  refine (mul_le_mul R (mul_le_mul (M 2 (by norm_num)) (M 1 (by norm_num)) mp₁ (by norm_num))
    (mul_nonneg mp₂ mp₁) (by norm_num)).trans ?_
  norm_num

theorem unitMoment_le_103 {m p : ℝ} (hm : 401 ≤ m) (hp : p ∈ Icc (-3:ℝ) 1) :
    unitMoment m p ≤ 103/100 := by
  let a := (1-p)/4
  let b := (p+3)/4
  have a₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp.2) (by norm_num)
  have b₀ : 0 ≤ b := div_nonneg (by linarith only [hp.1]) (by norm_num)
  have ha : a+b = 1 := by unfold a b; ring
  have h : a*(-3)+b*1 = p := by unfold a b; ring
  have mp : 0 < m := by linarith
  have E := (unitMoment_convexOn mp).2 (show (-3:ℝ) ∈ Ioi (-m) by change -m < -3; linarith)
    (show (1:ℝ) ∈ Ioi (-m) by change -m < 1; linarith) a₀ b₀ ha
  change unitMoment m (a*(-3)+b*1) ≤ a*unitMoment m (-3)+b*unitMoment m 1 at E
  rw [h,unitMoment_one mp] at E
  refine E.trans ?_
  have M := mul_le_mul_of_nonneg_left (unitMoment_neg_three_le hm) a₀
  linarith only [M,ha,b₀]

end GLZ.GammaExpectation
