module

public import GLZ.BinetScale
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Angular control of the Binet remainder gives a bound on a ratio
of Stirling factors that is uniform in the contrast of the two scales. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set MeasureTheory

noncomputable def angularBinetPoint (r θ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*I)

private theorem angularBinetPoint_re (r θ : ℝ) :
    (angularBinetPoint r θ).re = r*Real.cos θ := by
  simp [angularBinetPoint,mul_re,mul_im,Complex.exp_re]

theorem norm_moment_angular_sub_le {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0:ℝ) (Real.pi/2))
    (hθ₀ : θ < Real.pi/2) :
    ‖moment 0 (angularBinetPoint r θ)-moment 0 (r:ℂ)‖ ≤ θ/2 := by
  let w := angularBinetPoint r
  let F (x : ℝ) := moment 0 (w x)
  have p (x : ℝ) (hx : x ∈ Icc (0:ℝ) θ) : 0 < (w x).re := by
    rw [angularBinetPoint_re]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo
      ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans_le hx.1,hx.2.trans_lt hθ₀⟩)
  have dw (x : ℝ) : HasDerivAt w (w x*I) x := by
    have e : HasDerivAt w _ x := ((ofRealCLM.hasDerivAt.mul_const I).cexp.const_mul (r:ℂ))
    convert e using 1
    simp only [ofRealCLM_apply,ofReal_one,one_mul,w,angularBinetPoint,mul_assoc]
  have DF (x : ℝ) (hx : x ∈ Icc (0:ℝ) θ) : HasDerivAt F (-(moment 1 (w x))*(w x*I)) x :=
    (moment_deriv (p x hx) 0).comp x (dw x)
  have B (x : ℝ) (hx : x ∈ Icc (0:ℝ) θ) : ‖-(moment 1 (w x))*(w x*I)‖ ≤ 1/2 := by
    rw [← mul_assoc,neg_mul,norm_mul,norm_neg,norm_I,mul_one,mul_comm (moment 1 _)]
    exact norm_mul_moment_one (p x hx)
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (DF x hx).hasDerivWithinAt) B (convex_Icc 0 θ)
    (left_mem_Icc.mpr hθ.1) (right_mem_Icc.mpr hθ.1)
  simp only [sub_zero,Real.norm_of_nonneg hθ.1] at H
  simpa only [F,w,angularBinetPoint,ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
    show (1/2:ℝ)*θ = θ/2 by ring] using H

theorem realMoment_zero_anti : AntitoneOn (realMoment 0) (Ioi (0:ℝ)) := by
  intro r hr s hs hrs
  unfold realMoment
  apply setIntegral_mono_on (real_integrand_integrable hs 0) (real_integrand_integrable hr 0) measurableSet_Ioi
  intro t ht
  have q : Real.exp (-s*t) ≤ Real.exp (-r*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrs) ht.le)
  exact mul_le_mul_of_nonneg_left q
    (mul_nonneg (div_nonneg (kernel_nonneg ht) ht.le) (pow_nonneg ht.le _))

private theorem realMoment_at_one : realMoment 0 1 ≤ 1/12 := by
  simpa only [mul_one] using realMoment_zero_bound (show (0:ℝ) < 1 by norm_num)

theorem realStirlingRemainder_bound {r : ℝ} (hr : 0 < r) :
    Real.exp (realMoment 0 r) ≤ 3*max 1 (r^(-1/2:ℝ)) := by
  have E : Real.exp (1/12) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1/12:ℝ) ≤ 1)).trans Real.exp_one_lt_three.le
  rcases le_total 1 r with h | h
  · have B := (realMoment_zero_anti (show (1:ℝ) ∈ Ioi 0 by norm_num) hr h).trans realMoment_at_one
    exact ((Real.exp_le_exp.mpr B).trans E).trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) (r^(-1/2:ℝ))) (by norm_num : (0:ℝ) ≤ 3))
  · have b := norm_scaled_moment_difference hr one_pos (z := (1:ℂ)) (by simp)
    have h₁ : moment 0 (1:ℂ) = (realMoment 0 1:ℂ) := by
      simpa only [ofReal_one] using moment_ofReal 0 1
    rw [mul_one,ofReal_one,one_mul,moment_ofReal,h₁,← ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Real.log_one,sub_zero,abs_of_nonpos (Real.log_nonpos hr.le h)] at b
    have z : realMoment 0 r ≤ 1/12+(-1/2)*Real.log r := by
      linarith only [(abs_le.mp b).2,realMoment_at_one]
    refine (Real.exp_le_exp.mpr z).trans ?_
    rw [Real.exp_add,show (-1/2:ℝ)*Real.log r = Real.log r*(-1/2) by ring,
      ← Real.rpow_def_of_pos hr]
    exact mul_le_mul E (le_max_right (1:ℝ) (r^(-1/2:ℝ))) (Real.rpow_nonneg hr.le _) (by norm_num)

theorem angularStirlingLog_ratio_bound {a r θ : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hθ : θ ∈ Icc (0:ℝ) (Real.pi/2)) (hθ₁ : θ < Real.pi/2) :
    let s := angularBinetPoint r θ
    let L := moment 0 ((a:ℂ)*s)-moment 0 s
    ‖Complex.exp L‖ ≤ 9 ∧ ‖Complex.exp (-L)‖ ≤ 27*max 1 (r^(-1/2:ℝ)) := by
  let s := angularBinetPoint r θ
  let L := moment 0 ((a:ℂ)*s)-moment 0 s
  let K := realMoment 0 (a*r)-realMoment 0 r
  have ar : 0 < a*r := mul_pos (zero_lt_one.trans_le ha) hr
  have e : (a:ℂ)*s = angularBinetPoint (a*r) θ := by
    unfold s angularBinetPoint
    rw [ofReal_mul,mul_assoc]
  have k : ‖L-(K:ℂ)‖ ≤ θ := by
    unfold L K
    rw [e,ofReal_sub,← moment_ofReal,← moment_ofReal]
    have E : (moment 0 (angularBinetPoint (a*r) θ)-moment 0 s)-
        (moment 0 ((a*r:ℝ):ℂ)-moment 0 (r:ℂ)) =
      (moment 0 (angularBinetPoint (a*r) θ)-moment 0 ((a*r:ℝ):ℂ))-
        (moment 0 s-moment 0 (r:ℂ)) := by ring
    rw [E]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_moment_angular_sub_le ar hθ hθ₁)
      (norm_moment_angular_sub_le hr hθ hθ₁)).trans_eq (by ring))
  have E := abs_le.mp ((abs_re_le_norm (L-(K:ℂ))).trans k)
  rw [sub_re,ofReal_re] at E
  have Ku : K ≤ 0 := sub_nonpos.mpr (realMoment_zero_anti hr ar (le_mul_of_one_le_left hr.le ha))
  have Kl : -(realMoment 0 r) ≤ K := by
    unfold K
    linarith only [realMoment_nonneg 0 (a*r)]
  have t : Real.exp θ ≤ 9 := by
    apply ((Real.exp_le_exp.mpr (show θ ≤ 2 by linarith only [hθ.2,Real.pi_lt_four])).trans ?_)
    rw [show Real.exp (2:ℝ) = (Real.exp 1)^2 by
      simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 2]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans_eq (by norm_num)
  change ‖Complex.exp L‖ ≤ 9 ∧ ‖Complex.exp (-L)‖ ≤ _
  rw [Complex.norm_exp,Complex.norm_exp,neg_re]
  refine ⟨(Real.exp_le_exp.mpr (by linarith only [E.2,Ku])).trans t,?_⟩
  have R : -L.re ≤ θ+realMoment 0 r := by linarith only [E.1,Kl]
  refine (Real.exp_le_exp.mpr R).trans ?_
  rw [Real.exp_add]
  exact (mul_le_mul t (realStirlingRemainder_bound hr) (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)

end GLZ.Binet
