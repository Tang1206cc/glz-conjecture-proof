module

public import GLZ.BinetRationalUpper
public import GLZ.BinetArc

/-! The periodic Binet integral gives both the upper-half-plane Gamma
ratio and the sector estimate for its projection on the saddle ray. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set

private theorem squeeze_scale_constant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (b/a):ℂ) = Complex.exp (((Real.log b-Real.log a)/2:ℝ):ℂ) := by
  rw [← ofReal_exp,← Real.log_div hb.ne' ha.ne',Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (div_pos hb ha)]
  congr 2
  ring

theorem scaleStirling_eq_exp_rationalBinet {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : 0 < z.im) :
    scaleStirling a b z = Complex.exp (rationalBinet ((a:ℂ)*z)-rationalBinet ((b:ℂ)*z)) := by
  let F (t : ℝ) := ((t:ℂ)*z+1/2)*Complex.log ((t:ℂ)*z)-(t:ℂ)*z+
    ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+rationalBinet ((t:ℂ)*z)
  have Z : z ≠ 0 := fun h => hz.ne' (by rw [h,zero_im])
  have g {t : ℝ} (ht : 0 < t) : Gamma (1+(t:ℂ)*z) = Complex.exp (F t) := by
    rw [add_comm 1]
    apply gamma_add_one_rationalBinet
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos ht hz
  rw [scaleStirling,squeeze_scale_constant ha hb,g ha,g hb,← Complex.exp_sub,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  dsimp [F,scaleExponent]
  rw [Complex.log_ofReal_mul ha Z,Complex.log_ofReal_mul hb Z]
  push_cast
  ring

private theorem angularPoint_parts (r δ : ℝ) :
    (angularBinetPoint r δ).re = r*Real.cos δ ∧ (angularBinetPoint r δ).im = r*Real.sin δ := by
  unfold angularBinetPoint
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,zero_mul,mul_zero,
    sub_zero,add_zero,Complex.exp_re,Complex.exp_im,Real.exp_zero,one_mul,and_self]

private theorem moment_im_angular {r δ : ℝ} (hr : 0 < r)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    -(δ/2) ≤ (moment 0 (angularBinetPoint r δ)).im ∧
      (moment 0 (angularBinetPoint r δ)).im ≤ 0 := by
  obtain ⟨R,U⟩ := angularPoint_parts r δ
  have fp : 0 < (angularBinetPoint r δ).re := R.symm ▸ mul_pos hr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hδ.1,Real.pi_pos],hδ.2⟩)
  have up : 0 < (angularBinetPoint r δ).im := U.symm ▸ mul_pos hr
    (Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith only [hδ.2,Real.pi_pos]))
  have B := norm_moment_angular_sub_le hr (Ioo_subset_Icc_self hδ) hδ.2
  have H := (abs_im_le_norm _).trans B
  rw [sub_im,moment_ofReal,ofReal_im,sub_zero] at H
  exact ⟨(abs_le.mp H).1,rationalBinet_eq_moment fp ▸ rationalBinet_im_nonpos up fp.le⟩

noncomputable def angularScaleLog (a b δ q : ℝ) : ℂ :=
  moment 0 (angularBinetPoint (a*q) δ)-moment 0 (angularBinetPoint (b*q) δ)

theorem angularScaleLog_im_bound {a b q δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    |(angularScaleLog a b δ q).im| ≤ δ/2 := by
  obtain ⟨a₀,a₁⟩ := moment_im_angular (mul_pos ha hq) hδ
  obtain ⟨b₀,b₁⟩ := moment_im_angular (mul_pos hb hq) hδ
  rw [angularScaleLog,sub_im,abs_le]
  exact ⟨by linarith only [a₀,b₁],by linarith only [a₁,b₀]⟩

theorem scaleStirling_angular_eq {a b q δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    scaleStirling a b (angularBinetPoint q δ) = Complex.exp (angularScaleLog a b δ q) := by
  have hp : 0 < (angularBinetPoint q δ).re := (angularPoint_parts q δ).1.symm ▸
    mul_pos hq (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hδ.1,Real.pi_pos],hδ.2⟩)
  have e (p : ℝ) : (p:ℂ)*angularBinetPoint q δ = angularBinetPoint (p*q) δ := by
    simp only [angularBinetPoint,ofReal_mul,mul_assoc]
  rw [scaleStirling_eq_exp_moments ha hb hp,angularScaleLog,e,e]

theorem angularScaleLog_logRadius_lipschitz {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) (x y : ℝ) :
    ‖angularScaleLog a b δ (Real.exp x)-angularScaleLog a b δ (Real.exp y)‖ ≤ |x-y| := by
  let Z (p x : ℝ) := angularBinetPoint (p*Real.exp x) δ
  let F (x : ℝ) := angularScaleLog a b δ (Real.exp x)
  have zp {p : ℝ} (hp : 0 < p) (u : ℝ) : 0 < (Z p u).re := by
    change 0 < (angularBinetPoint (p*Real.exp u) δ).re
    rw [(angularPoint_parts _ _).1]
    exact mul_pos (mul_pos hp (Real.exp_pos _))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith only [hδ.1,Real.pi_pos],hδ.2⟩)
  have dz (p u : ℝ) : HasDerivAt (Z p) (Z p u) u :=
    (((Real.hasDerivAt_exp u).const_mul p).ofReal_comp).mul_const _
  let D (u : ℝ) := -moment 1 (Z a u)*Z a u-(-moment 1 (Z b u)*Z b u)
  have df (u : ℝ) : HasDerivAt F (D u) u := by
    have h := ((moment_deriv (zp ha u) 0).scomp u (dz a u)).sub
      ((moment_deriv (zp hb u) 0).scomp u (dz b u))
    change HasDerivAt F (Z a u*(-moment 1 (Z a u))-Z b u*(-moment 1 (Z b u))) u at h
    convert h using 1
    unfold D
    ring
  have B (u : ℝ) : ‖D u‖ ≤ 1 := by
    unfold D
    refine (norm_sub_le _ _).trans ?_
    simp only [neg_mul,norm_neg,mul_comm (moment 1 _)]
    linarith only [norm_mul_moment_one (zp ha u),norm_mul_moment_one (zp hb u)]
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (_ : u ∈ (Set.univ : Set ℝ)) => (df u).hasDerivWithinAt)
    (fun u (_ : u ∈ (Set.univ : Set ℝ)) => B u)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ y) (mem_univ x)
  simpa only [F,Real.norm_eq_abs,one_mul] using H

end GLZ.Binet
