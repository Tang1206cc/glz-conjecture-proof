module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Monotonicity and elementary bounds for the kernel in Binet's second
integral. These estimates control the normalized Gamma factors on rays. -/

@[expose] public section

namespace GLZ.Binet

open Real Set

noncomputable def auxKernel (x : ℝ) : ℝ := cosh x/sinh x-1/x

noncomputable def kernel (t : ℝ) : ℝ := auxKernel (t/2)/2

private theorem nonneg_from_zero {f f' : ℝ → ℝ}
    (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x > 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have M : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).hasDerivWithinAt
    · exact fun x hx => hp x (by rwa [interior_Ici] at hx)
  simpa only [h0] using M (le_refl (0:ℝ)) hx hx

private theorem sinh_support {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x*cosh x-sinh x := by
  refine nonneg_from_zero (f := fun t => t*cosh t-sinh t)
    (f' := fun t => t*sinh t) (by simp) ?_ ?_ hx
  · intro x
    have D : HasDerivAt (fun t => t*cosh t-sinh t) _ x :=
      ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    convert D using 1
    simp only [id_eq, one_mul]
    ring
  · exact fun t ht => mul_nonneg ht.le (sinh_nonneg_iff.mpr ht.le)

theorem auxKernel_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ auxKernel x := by
  have hs := sinh_pos_iff.mpr hx
  unfold auxKernel
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ hx hs, one_mul, mul_comm]
  exact sub_nonneg.mp (sinh_support hx.le)

private theorem sinh_upper_support {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1+x^2/3)*sinh x-x*cosh x := by
  refine nonneg_from_zero (f := fun t => (1+t^2/3)*sinh t-t*cosh t)
    (f' := fun t => (t/3)*(t*cosh t-sinh t)) (by simp) ?_ ?_ hx
  · intro t
    have h := ((((hasDerivAt_id t).pow 2).div_const 3).const_add 1).mul (hasDerivAt_sinh t)
    have D : HasDerivAt (fun u => (1+u^2/3)*sinh u-u*cosh u) _ t :=
      h.sub ((hasDerivAt_id t).mul (hasDerivAt_cosh t))
    convert D using 1
    norm_num
    ring
  · exact fun t ht => mul_nonneg (by positivity) (sinh_support ht.le)

theorem auxKernel_le_linear {x : ℝ} (hx : 0 < x) : auxKernel x ≤ x/3 := by
  have hs := sinh_pos_iff.mpr hx
  unfold auxKernel
  rw [sub_le_iff_le_add, show x/3+1/x = (1+x^2/3)/x by field_simp; ring,
    div_le_div_iff₀ hs hx, mul_comm (cosh x) x]
  exact sub_nonneg.mp (sinh_upper_support hx.le)

private theorem cosh_div_sinh_sub_one {x : ℝ} (hx : 0 < x) :
    cosh x/sinh x-1 = 2/(exp (2*x)-1) := by
  have hp : 0 < exp (2*x)-1 := by
    have := exp_lt_exp.mpr (show 0 < 2*x by positivity)
    rwa [exp_zero, ← sub_pos] at this
  have hs := sinh_pos_iff.mpr hx
  rw [cosh_eq, sinh_eq, exp_neg, show 2*x=x+x by ring, exp_add] at *
  let a := exp x
  change 0 < a*a-1 at hp
  have hn : a ≠ 0 := (exp_pos _).ne'
  change (a+a⁻¹)/2/((a-a⁻¹)/2)-1 = 2/(a*a-1)
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hs₁ : a-a⁻¹ = (a*a-1)/a := by field_simp
  have hs₂ : a+a⁻¹ = (a*a+1)/a := by field_simp
  rw [hs₁, hs₂, div_div_div_cancel_right₀ hn]
  calc
    _ = ((a*a+1)-(a*a-1))/(a*a-1) := by rw [sub_div, div_self hp.ne']
    _ = _ := by ring_nf

theorem auxKernel_le_one {x : ℝ} (hx : 0 < x) : auxKernel x ≤ 1 := by
  have e : 2*x ≤ exp (2*x)-1 := by linarith [add_one_le_exp (2*x)]
  have ep : 0 < exp (2*x)-1 := (show 0 < 2*x by positivity).trans_le e
  have h : 2/(exp (2*x)-1) ≤ 1/x := by
    rw [div_le_div_iff₀ ep hx, one_mul]
    exact e
  have eq := cosh_div_sinh_sub_one hx
  unfold auxKernel
  linarith

private theorem auxKernel_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt auxKernel (1/x^2-1/(sinh x)^2) x := by
  have hs := sinh_pos_iff.mpr hx
  have D := ((hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs.ne').sub
    ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) hx.ne')
  have E : HasDerivAt auxKernel _ x := D
  convert E using 1
  simp only [id_eq, one_mul, zero_mul, zero_sub]
  have eq : sinh x*sinh x-cosh x*cosh x = -1 := by nlinarith [cosh_sq_sub_sinh_sq x]
  rw [eq]
  ring

theorem auxKernel_monotone : MonotoneOn auxKernel (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (f' := fun x => 1/x^2-1/(sinh x)^2)
  · exact fun _ hx => (auxKernel_deriv hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (auxKernel_deriv hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hp : 0 < x := hx
    have hs := sinh_pos_iff.mpr hp
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos hp), one_mul, one_mul]
    exact pow_le_pow_left₀ hp.le (self_le_sinh_iff.mpr hp.le) _

private theorem pair_support {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x^2+x/2*sinh (2*x)-cosh (2*x)+1 := by
  have ds (t : ℝ) : HasDerivAt (fun y : ℝ => sinh (2*y)) (2*cosh (2*t)) t := by
    have lin : HasDerivAt (fun y : ℝ => 2*y) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    have D : HasDerivAt (fun y : ℝ => sinh (2*y)) _ t := (hasDerivAt_sinh (2*t)).comp t lin
    simpa only [mul_comm (cosh (2*t)) 2] using D
  have dc (t : ℝ) : HasDerivAt (fun y : ℝ => cosh (2*y)) (2*sinh (2*t)) t := by
    have lin : HasDerivAt (fun y : ℝ => 2*y) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2:ℝ)
    have D : HasDerivAt (fun y : ℝ => cosh (2*y)) _ t := (hasDerivAt_cosh (2*t)).comp t lin
    simpa only [mul_comm (sinh (2*t)) 2] using D
  have h₂ {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 2-2*cosh (2*y)+2*y*sinh (2*y) := by
    refine nonneg_from_zero (f := fun t => 2-2*cosh (2*t)+2*t*sinh (2*t))
      (f' := fun t => 2*((2*t)*cosh (2*t)-sinh (2*t))) (by norm_num) ?_ ?_ hy
    · intro t
      have D : HasDerivAt (fun u => 2-2*cosh (2*u)+2*u*sinh (2*u)) _ t :=
        (((dc t).const_mul 2).const_sub 2).add (((hasDerivAt_id t).const_mul 2).mul (ds t))
      convert D using 1
      simp only [id_eq]
      ring
    · exact fun t ht => mul_nonneg (by norm_num) (sinh_support (by positivity : 0 ≤ 2*t))
  have h₁ {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 2*y+y*cosh (2*y)-3/2*sinh (2*y) := by
    refine nonneg_from_zero (f := fun t => 2*t+t*cosh (2*t)-3/2*sinh (2*t))
      (f' := fun t => 2-2*cosh (2*t)+2*t*sinh (2*t)) (by norm_num) ?_ ?_ hy
    · intro t
      have D : HasDerivAt (fun u => 2*u+u*cosh (2*u)-3/2*sinh (2*u)) _ t :=
        (((hasDerivAt_id t).const_mul 2).add ((hasDerivAt_id t).mul (dc t))).sub
          ((ds t).const_mul (3/2))
      convert D using 1
      simp only [id_eq]
      ring
    · exact fun t ht => h₂ ht.le
  refine nonneg_from_zero (f := fun t => t^2+t/2*sinh (2*t)-cosh (2*t)+1)
    (f' := fun t => 2*t+t*cosh (2*t)-3/2*sinh (2*t)) (by norm_num) ?_ ?_ hx
  · intro t
    have D : HasDerivAt (fun u => u^2+u/2*sinh (2*u)-cosh (2*u)+1) _ t :=
      ((((hasDerivAt_id t).pow 2).add (((hasDerivAt_id t).div_const 2).mul (ds t))).sub
        (dc t)).add_const 1
    convert D using 1
    norm_num
    ring
  · exact fun t ht => h₁ ht.le

theorem auxKernel_div_antitone : AntitoneOn (fun x => auxKernel x/x) (Ioi 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ)) (f' := fun x =>
    -(x^2+x/2*sinh (2*x)-cosh (2*x)+1)/(x^3*(sinh x)^2))
  · exact fun x hx => ((auxKernel_deriv hx).div (hasDerivAt_id x) (ne_of_gt hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hp : 0 < x := hx
    have hs := sinh_pos_iff.mpr hp
    apply HasDerivAt.hasDerivWithinAt
    have D : HasDerivAt (fun y => auxKernel y/y) _ x :=
      (auxKernel_deriv hp).div (hasDerivAt_id x) hp.ne'
    convert D using 1
    change -(x^2+x/2*sinh (2*x)-cosh (2*x)+1)/(x^3*(sinh x)^2) =
      ((1/x^2-1/(sinh x)^2)*x-auxKernel x*1)/x^2
    rw [auxKernel, sinh_two_mul, cosh_two_mul]
    field_simp
    linear_combination cosh_sq_sub_sinh_sq x
  · intro x hx
    rw [interior_Ioi] at hx
    have hp : 0 < x := hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pair_support hp.le))
      (mul_nonneg (pow_nonneg hp.le _) (sq_nonneg _))

theorem kernel_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ kernel t :=
  div_nonneg (auxKernel_nonneg (by positivity)) (by norm_num)

theorem kernel_le_half {t : ℝ} (ht : 0 < t) : kernel t ≤ 1/2 :=
  div_le_div_of_nonneg_right (auxKernel_le_one (by positivity)) (by norm_num)

theorem kernel_div_le {t : ℝ} (ht : 0 < t) : kernel t/t ≤ 1/12 := by
  have h := auxKernel_le_linear (x := t/2) (by positivity)
  apply (div_le_iff₀ ht).mpr
  unfold kernel
  linarith

theorem kernel_monotone : MonotoneOn kernel (Ioi 0) := by
  intro x hx y hy hle
  change 0 < x at hx
  change 0 < y at hy
  exact div_le_div_of_nonneg_right
    (auxKernel_monotone (by show 0 < x/2; positivity) (by show 0 < y/2; positivity)
      (div_le_div_of_nonneg_right hle (by norm_num))) (by norm_num)

theorem kernel_div_antitone : AntitoneOn (fun t => kernel t/t) (Ioi 0) := by
  intro x hx y hy hle
  change 0 < x at hx
  change 0 < y at hy
  have h := auxKernel_div_antitone (show 0 < x/2 by positivity) (show 0 < y/2 by positivity)
    (div_le_div_of_nonneg_right hle (by norm_num))
  change auxKernel (y/2)/(y/2) ≤ auxKernel (x/2)/(x/2) at h
  change auxKernel (y/2)/2/y ≤ auxKernel (x/2)/2/x
  have e (t : ℝ) (ht : 0 < t) : auxKernel (t/2)/2/t = (auxKernel (t/2)/(t/2))/4 := by
    field_simp
    ring
  rw [e x hx, e y hy]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem kernel_eq_exp {t : ℝ} (ht : 0 < t) :
    kernel t = 1/2+1/(exp t-1)-1/t := by
  have eq := cosh_div_sinh_sub_one (x := t/2) (by positivity)
  rw [show 2*(t/2)=t by ring] at eq
  have e : (1:ℝ)/(t/2) = 2/t := by field_simp
  unfold kernel auxKernel
  rw [e]
  linear_combination eq/2

theorem kernel_mul_sub_exp {t : ℝ} (ht : 0 < t) :
    (1-exp (-t))*kernel t = (1+exp (-t))/2-(1-exp (-t))/t := by
  have ep := exp_pos t
  have hd : exp t-1 ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (by simpa using exp_lt_exp.mpr ht))
  rw [kernel_eq_exp ht, exp_neg]
  field_simp [ep.ne', hd, ht.ne']
  ring

theorem kernel_differentiableAt {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ kernel t := by
  have hd : DifferentiableAt ℝ (fun t => t/2) t := differentiableAt_id.div_const 2
  exact ((auxKernel_deriv (show 0 < t/2 by positivity)).differentiableAt.comp t hd).div_const 2

end GLZ.Binet
