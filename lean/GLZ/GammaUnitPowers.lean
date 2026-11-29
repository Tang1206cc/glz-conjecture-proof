module

public import GLZ.PositiveGammaWeight
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Power and weight estimates for a Gamma variable divided by its mean.
The linear term in the power expansion is centered by the exact mean. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Filter
open scoped Topology

private theorem rpow_le_unit_interval {u v p : ℝ} (hu : 0 < u) (hv : v ∈ uIcc 1 u) (hp : p ≤ 0) :
    v^p ≤ max 1 (u^p) := by
  refine (Real.rpow_le_rpow_of_nonpos (lt_min zero_lt_one hu) hv.1 hp).trans ?_
  rcases le_total u 1 with h | h
  · rw [min_eq_right h]; exact le_max_right _ _
  · rw [min_eq_left h,Real.one_rpow]; exact le_max_left _ _

theorem abs_unitPower_sub_one_le {u p : ℝ} (hu : 0 < u) (hp : p ≤ 1) :
    |u^p-1| ≤ (|p| * max 1 (u^(p-1)))*|u-1| := by
  have d (v : ℝ) (hv : v ∈ uIcc 1 u) : HasDerivWithinAt (fun x : ℝ => x^p)
      (p*v^(p-1)) (uIcc 1 u) v := by
    have vp : 0 < v := (lt_min zero_lt_one hu).trans_le hv.1
    exact (Real.hasDerivAt_rpow_const (Or.inl vp.ne')).hasDerivWithinAt
  have b (v : ℝ) (hv : v ∈ uIcc 1 u) : ‖p*v^(p-1)‖ ≤ |p| * max 1 (u^(p-1)) := by
    have vp : 0 < v := (lt_min zero_lt_one hu).trans_le hv.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg vp.le _)]
    exact mul_le_mul_of_nonneg_left (rpow_le_unit_interval hu hv (sub_nonpos.mpr hp)) (abs_nonneg _)
  simpa only [Real.norm_eq_abs,Real.one_rpow] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d b (convex_Icc _ _) left_mem_uIcc right_mem_uIcc

theorem abs_unitTwoThirds_sub_one_le {u : ℝ} (hu : 0 < u) :
    |u^(2/3:ℝ)-1| ≤ (2/3)*max 1 (u^(-1/3:ℝ))*|u-1| := by
  simpa only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3),
    show (2/3:ℝ)-1 = -1/3 by norm_num] using
    abs_unitPower_sub_one_le hu (p := 2/3) (by norm_num)

theorem unitAmplitude_interval {a b t u : ℝ} (hb : 0 < b) (hab : b ≤ a) (ht : 0 < t)
    (hu : 0 < u) :
    let p := u^(-1/3:ℝ)*(gammaWeight a b (t*u)/gammaWeight a b t)
    p ∈ Icc (min (u^(-1/3:ℝ)) (u^(1/6:ℝ))) (max (u^(-1/3:ℝ)) (u^(1/6:ℝ))) := by
  let r := u^(-1/3:ℝ)
  have p : 0 ≤ r := Real.rpow_nonneg hu.le _
  obtain ⟨h₁,h₂⟩ := gammaWeight_ratio_bounds hb hab ht hu
  have e : r*Real.sqrt u = u^(1/6:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hu]
    congr 1
    ring
  change min r (u^(1/6:ℝ)) ≤ r*(gammaWeight a b (t*u)/gammaWeight a b t) ∧
    r*(gammaWeight a b (t*u)/gammaWeight a b t) ≤ max r (u^(1/6:ℝ))
  rw [← e]
  rcases le_total (Real.sqrt u) 1 with h | h
  · have Q := mul_le_of_le_one_right p h
    rw [min_eq_right Q,max_eq_left Q]
    simp only [min_eq_right h,max_eq_left h] at h₁ h₂
    exact ⟨mul_le_mul_of_nonneg_left h₁ p,mul_le_of_le_one_right p h₂⟩
  · have Q := le_mul_of_one_le_right p h
    rw [min_eq_left Q,max_eq_right Q]
    simp only [min_eq_left h,max_eq_right h] at h₁ h₂
    exact ⟨le_mul_of_one_le_right p h₁,mul_le_mul_of_nonneg_left h₂ p⟩

theorem unitAmplitude_abs_sub_one_le {u w : ℝ} (hu : 0 < u)
    (hw : w ∈ Icc (min (u^(-1/3:ℝ)) (u^(1/6:ℝ))) (max (u^(-1/3:ℝ)) (u^(1/6:ℝ)))) :
    |w-1| ≤ (1/3)*(1+u^(-4/3:ℝ))*|u-1| := by
  let C := (1/3:ℝ)*(1+u^(-4/3:ℝ))*|u-1|
  have B (p : ℝ) (hp : p ∈ Icc (-1/3:ℝ) (1/6)) : |u^p-1| ≤ C := by
    have p₁ := hp.1
    have p₂ := hp.2
    have h : |p| ≤ 1/3 := abs_le.mpr ⟨by linarith only [p₁],by linarith only [p₂]⟩
    have pp : p-1 ≤ 0 := by linarith only [p₂]
    have V : max 1 (u^(p-1)) ≤ 1+u^(-4/3:ℝ) := by
      apply max_le (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
      rcases le_total u 1 with h₁ | h₂
      · exact (Real.rpow_le_rpow_of_exponent_ge hu h₁ (by linarith only [p₁])).trans
          (le_add_of_nonneg_left zero_le_one)
      · have P := Real.rpow_le_rpow_of_nonpos zero_lt_one h₂ pp
        rw [Real.one_rpow] at P
        exact P.trans (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
    exact (abs_unitPower_sub_one_le (p := p) hu (by linarith only [p₂])).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul h V (zero_le_one.trans (le_max_left _ _)) (by norm_num))
        (abs_nonneg _))
  have A := abs_le.mp (B (-1/3) (by norm_num))
  have D := abs_le.mp (B (1/6) (by norm_num))
  have L : 1-C ≤ w :=
    (le_min (by linarith only [A.1] : 1-C ≤ u^(-1/3:ℝ))
      (by linarith only [D.1] : 1-C ≤ u^(1/6:ℝ))).trans hw.1
  have R : w ≤ 1+C := hw.2.trans (max_le (by linarith only [A.2]) (by linarith only [D.2]))
  change |w-1| ≤ C
  exact abs_le.mpr ⟨by linarith only [L],by linarith only [R]⟩

theorem unitTwoThirds_taylor_le {u : ℝ} (hu : 0 < u) :
    |u^(2/3:ℝ)-1-(2/3)*(u-1)| ≤ (1/9)*(1+u^(-4/3:ℝ))*(u-1)^2 := by
  rcases eq_or_ne (1:ℝ) u with rfl | hn
  · simp
  let f (v : ℝ) := v^(2/3:ℝ)
  let d (v : ℝ) := (2/3:ℝ)*v^(-1/3:ℝ)
  have hpos (v : ℝ) (hv : v ∈ uIcc 1 u) : 0 < v := (lt_min zero_lt_one hu).trans_le hv.1
  have hD : ContDiffOn ℝ 2 f (uIcc 1 u) :=
    fun v hv => (Real.contDiffAt_rpow_const_of_ne (hpos v hv).ne').contDiffWithinAt
  obtain ⟨z,hz,Q⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 1) hn hD
  have zp : 0 < z := hpos z ⟨hz.1.le,hz.2.le⟩
  have fd (v : ℝ) (hv : 0 < v) : HasDerivAt f (d v) v := by
    simpa only [f,d,show (2/3:ℝ)-1 = -1/3 by norm_num] using
      Real.hasDerivAt_rpow_const (p := 2/3) (Or.inl hv.ne')
  have du : HasDerivAt d (-(2/9)*z^(-4/3:ℝ)) z := by
    have H := (Real.hasDerivAt_rpow_const (p := -1/3) (Or.inl zp.ne')).const_mul (2/3)
    change HasDerivAt d _ z at H
    convert H using 1
    rw [show (-1/3:ℝ)-1 = -4/3 by norm_num]
    ring
  have sd : deriv (deriv f) z = -(2/9)*z^(-4/3:ℝ) := by
    apply HasDerivAt.deriv
    apply du.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds zp] with v hv
    exact (fd v hv).deriv
  have D : ContDiffAt ℝ 1 f 1 := Real.contDiffAt_rpow_const_of_ne (by norm_num)
  have P : taylorWithinEval f 1 (uIcc 1 u) 1 u = 1+(2/3)*(u-1) := by
    change taylorWithinEval f (0+1) (uIcc 1 u) 1 u = _
    rw [taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [Nat.zero_add]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn) D left_mem_uIcc,
      iteratedDeriv_one,(fd 1 zero_lt_one).deriv]
    norm_num [f,d,smul_eq_mul]
    ring
  rw [P,iteratedDeriv_succ,iteratedDeriv_one,sd] at Q
  have E : z^(-4/3:ℝ) ≤ 1+u^(-4/3:ℝ) :=
    (rpow_le_unit_interval hu ⟨hz.1.le,hz.2.le⟩ (by norm_num : (-4/3:ℝ) ≤ 0)).trans
      (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _)) (le_add_of_nonneg_left zero_le_one))
  rw [show u^(2/3:ℝ)-1-(2/3)*(u-1) = f u-(1+(2/3)*(u-1)) by unfold f; ring,Q]
  norm_num [Nat.factorial,abs_div,abs_mul,abs_of_nonneg (Real.rpow_nonneg zp.le _),
    abs_of_nonneg (sq_nonneg (u-1))]
  nlinarith only [mul_le_mul_of_nonneg_right E (sq_nonneg (u-1))]

end GLZ.PositivePhase
