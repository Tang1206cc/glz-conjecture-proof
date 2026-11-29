module

public import GLZ.BinetRationalBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The Binet correction along an upper-half-plane ray is Lipschitz
in both log radius and inverse radius. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set

private theorem ray_sector_scale {z : ℂ} (hz : 0 < z.im) (h : -(42/100)*‖z‖ ≤ z.re)
    {a : ℝ} (ha : 0 < a) :
    0 < ((a:ℂ)*z).im ∧ -(42/100)*‖(a:ℂ)*z‖ ≤ ((a:ℂ)*z).re := by
  simp only [mul_im,mul_re,ofReal_re,ofReal_im,zero_mul,add_zero,sub_zero,
    norm_mul,Complex.norm_of_nonneg ha.le]
  exact ⟨mul_pos ha hz,by nlinarith only [mul_le_mul_of_nonneg_left h ha.le]⟩

theorem rationalBinet_log_radius {z : ℂ} (hz : 0 < z.im) (h : -(42/100)*‖z‖ ≤ z.re)
    (x y : ℝ) :
    ‖rationalBinet ((Real.exp x:ℂ)*z)-rationalBinet ((Real.exp y:ℂ)*z)‖ ≤ 2*|x-y| := by
  let Z (u : ℝ) := (Real.exp u:ℂ)*z
  let R (u : ℝ) := rationalBinet (Z u)
  let D (u : ℝ) := deriv rationalBinet (Z u)*Z u
  have dz (u : ℝ) : HasDerivAt Z (Z u) u := ((Real.hasDerivAt_exp u).ofReal_comp).mul_const z
  have d (u : ℝ) : HasDerivAt R (D u) u := by
    have p : 0 < (Z u).im := (ray_sector_scale hz h (Real.exp_pos u)).1
    have e := (rationalBinet_deriv p).differentiableAt.hasDerivAt.scomp u (dz u)
    change HasDerivAt R (Z u * deriv rationalBinet (Z u)) u at e
    simpa only [D,mul_comm] using e
  have M (u : ℝ) : ‖D u‖ ≤ 2 := by
    obtain ⟨A,B⟩ := ray_sector_scale hz h (Real.exp_pos u)
    unfold D
    rw [mul_comm]
    exact (norm_rationalBinet_deriv_sector A B).2
  simpa only [R,Z,Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (_ : u ∈ (univ : Set ℝ)) => (d u).hasDerivWithinAt)
    (fun u (_ : u ∈ (univ : Set ℝ)) => M u)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ y) (mem_univ x)

theorem rationalBinet_inverse_radius {z : ℂ} (hz : 0 < z.im) (h : -(42/100)*‖z‖ ≤ z.re)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖rationalBinet ((a:ℂ)*z)-rationalBinet ((b:ℂ)*z)‖ ≤
      ((44/100)/‖z‖)*|a⁻¹-b⁻¹| := by
  let Z (u : ℝ) := ((u⁻¹:ℝ):ℂ)*z
  let R (u : ℝ) := rationalBinet (Z u)
  let D (u : ℝ) := deriv rationalBinet (Z u)*(((-1/u^2:ℝ):ℂ)*z)
  have Zp : 0 < ‖z‖ := hz.trans_le (im_le_norm z)
  have dz {u : ℝ} (hu : 0 < u) : HasDerivAt Z (((-1/u^2:ℝ):ℂ)*z) u := by
    have e := (((hasDerivAt_id u).inv hu.ne').ofReal_comp).mul_const z
    simpa only [Z,Pi.inv_apply,id_eq] using e
  have d {u : ℝ} (hu : 0 < u) : HasDerivAt R (D u) u := by
    have p : 0 < (Z u).im := (ray_sector_scale hz h (inv_pos.mpr hu)).1
    have e := (rationalBinet_deriv p).differentiableAt.hasDerivAt.scomp u (dz hu)
    change HasDerivAt R ((((-1/u^2:ℝ):ℂ)*z)*deriv rationalBinet (Z u)) u at e
    simpa only [D,mul_comm] using e
  have M {u : ℝ} (hu : 0 < u) : ‖D u‖ ≤ (44/100)/‖z‖ := by
    have ip := inv_pos.mpr hu
    obtain ⟨A,B⟩ := ray_sector_scale hz h ip
    have bound := (norm_rationalBinet_deriv_sector A B).1
    have E : ‖Z u‖ = u⁻¹*‖z‖ := by unfold Z; rw [norm_mul,Complex.norm_of_nonneg ip.le]
    have F : ‖(((-1/u^2:ℝ):ℂ)*z)‖ = (1/u^2)*‖z‖ := by
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos (pow_pos hu 2)]
    unfold D
    rw [norm_mul,F]
    calc
      _ ≤ ((44/100)/‖Z u‖^2)*((1/u^2)*‖z‖) := mul_le_mul_of_nonneg_right bound (by positivity)
      _ = _ := by rw [E]; field_simp [hu.ne',Zp.ne'] <;> ring
  have e := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioi (0:ℝ))
    (fun u hu => (d hu).hasDerivWithinAt) (fun u hu => M hu) (convex_Ioi _)
    (show b⁻¹ ∈ Ioi (0:ℝ) from inv_pos.mpr hb) (show a⁻¹ ∈ Ioi (0:ℝ) from inv_pos.mpr ha)
  simpa only [R,Z,inv_inv,Real.norm_eq_abs] using e

end GLZ.Binet
