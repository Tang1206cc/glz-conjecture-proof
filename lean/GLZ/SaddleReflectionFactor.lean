module

public import GLZ.SaddlePhase
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! On a common rotated ray the reflected branch contributes one
factor. Its angular and logarithmic changes remain bounded as the
branch gap tends to zero. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def reflectedRay (θ q : ℝ) : ℂ := (q:ℂ)*Complex.exp (-(θ:ℂ)*I)

noncomputable def saddleReflectionFactor (θ q : ℝ) : ℂ :=
  1-Complex.exp (-reflectedRay θ q)

private theorem reflectedRay_parts (θ q : ℝ) :
    (reflectedRay θ q).re = q*Real.cos θ ∧ (reflectedRay θ q).im = -q*Real.sin θ := by
  constructor <;> simp only [reflectedRay,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,neg_re,neg_im,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one,Complex.exp_re,Complex.exp_im,
    neg_zero,Real.exp_zero,one_mul,Real.sin_neg,Real.cos_neg,mul_neg,neg_mul]

private theorem saddleReflection_re_lower (θ q : ℝ) :
    1-Real.exp (-(q*Real.cos θ)) ≤ (saddleReflectionFactor θ q).re := by
  rw [saddleReflectionFactor,sub_re,one_re,Complex.exp_re,neg_re,neg_im,Real.cos_neg,
    (reflectedRay_parts θ q).1]
  exact sub_le_sub_left (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) 1

private theorem saddleReflection_im_bound {θ q : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ Real.sin θ) :
    |(saddleReflectionFactor θ q).im| ≤ Real.exp (-(q*Real.cos θ))*(q*Real.sin θ) := by
  rw [saddleReflectionFactor,sub_im,one_im,zero_sub,abs_neg,Complex.exp_im,neg_re,neg_im,
    (reflectedRay_parts θ q).1,(reflectedRay_parts θ q).2,abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h : |Real.sin (-(-q*Real.sin θ))| ≤ |-(-q*Real.sin θ)| := Real.abs_sin_le_abs
  rw [abs_neg,abs_mul,abs_neg,abs_of_nonneg hq,abs_of_nonneg hs] at h
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

private theorem reflected_exponential_bound (x : ℝ) :
    x*Real.exp (-x) ≤ 1-Real.exp (-x) := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,add_mul,one_mul] at a
  linarith only [a]

theorem saddleReflection_positive {θ q : ℝ} (hθ : θ ∈ Ico (0:ℝ) (Real.pi/2)) (hq : 0 < q) :
    0 < (saddleReflectionFactor θ q).re := by
  have c := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2⟩
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hq c)))).trans_le
    (saddleReflection_re_lower θ q)

theorem saddleReflection_arg_le {θ q : ℝ} (hθ : θ ∈ Ico (0:ℝ) (Real.pi/2)) (hq : 0 < q) :
    |(saddleReflectionFactor θ q).arg| ≤ θ := by
  let F := saddleReflectionFactor θ q
  have cs := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2⟩
  have ss := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2,Real.pi_pos])
  have fp : 0 < F.re := saddleReflection_positive hθ hq
  have a : |F.im| * Real.cos θ ≤ Real.sin θ*F.re := by
    calc
      _ ≤ (Real.exp (-(q*Real.cos θ))*(q*Real.sin θ))*Real.cos θ :=
        mul_le_mul_of_nonneg_right (saddleReflection_im_bound hq.le ss) cs.le
      _ = Real.sin θ*((q*Real.cos θ)*Real.exp (-(q*Real.cos θ))) := by ring
      _ ≤ Real.sin θ*F.re := mul_le_mul_of_nonneg_left
        ((reflected_exponential_bound _).trans (saddleReflection_re_lower θ q)) ss
  have b : |Real.tan F.arg| ≤ Real.tan θ := by
    rw [Complex.tan_arg,abs_div,abs_of_pos fp,Real.tan_eq_sin_div_cos]
    exact (div_le_div_iff₀ fp cs).mpr a
  have m := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl fp))
  have t : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2⟩
  have n : -θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith only [hθ.2],
    by linarith only [hθ.1,Real.pi_pos]⟩
  obtain ⟨l,u⟩ := abs_le.mp b
  rw [← Real.tan_neg] at l
  exact abs_le.mpr ⟨(Real.strictMonoOn_tan.le_iff_le n m).mp l,
    (Real.strictMonoOn_tan.le_iff_le m t).mp u⟩

noncomputable def saddleReflectionLog (θ gap x : ℝ) : ℂ :=
  Complex.log (saddleReflectionFactor θ (gap*Real.exp x))

theorem saddleReflectionLog_lipschitz {θ gap : ℝ} (hθ : θ ∈ Icc (0:ℝ) (Real.pi/4))
    (hg : 0 < gap) (x y : ℝ) :
    ‖saddleReflectionLog θ gap x-saddleReflectionLog θ gap y‖ ≤ 2*|x-y| := by
  let Z (t : ℝ) := reflectedRay θ (gap*Real.exp t)
  let F (t : ℝ) := saddleReflectionFactor θ (gap*Real.exp t)
  let G := saddleReflectionLog θ gap
  have hθ' : θ ∈ Ico (0:ℝ) (Real.pi/2) := ⟨hθ.1,by linarith only [hθ.2,Real.pi_pos]⟩
  have cp : (1/2:ℝ) ≤ Real.cos θ := by
    have p := Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith only [Real.pi_pos] :
      Real.pi/4 ≤ Real.pi) hθ.2
    rw [Real.cos_pi_div_four] at p
    have q : (1:ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    linarith only [p,q]
  have dz (t : ℝ) : HasDerivAt Z (Z t) t :=
    (((Real.hasDerivAt_exp t).const_mul gap).ofReal_comp).mul_const _
  have df (t : ℝ) : HasDerivAt F (Z t*Complex.exp (-Z t)) t := by
    have f := ((dz t).neg.cexp).const_sub 1
    change HasDerivAt F _ t at f
    convert f using 1
    simp only [Pi.neg_apply]
    ring
  have f₀ (t : ℝ) : 0 < (F t).re := saddleReflection_positive hθ' (mul_pos hg (Real.exp_pos _))
  have d (t : ℝ) :
      HasDerivAt G ((F t)⁻¹*(Z t*Complex.exp (-Z t))) t := by
    have e := (Complex.hasDerivAt_log (mem_slitPlane_iff.mpr (Or.inl (f₀ t)))).scomp t (df t)
    change HasDerivAt G ((Z t*Complex.exp (-Z t))*(F t)⁻¹) t at e
    simpa only [mul_comm (Z t*Complex.exp (-Z t))] using e
  have B (t : ℝ) : ‖(F t)⁻¹*(Z t*Complex.exp (-Z t))‖ ≤ 2 := by
    let q := gap*Real.exp t
    let u := q*Real.cos θ
    let z := Z t
    have qp : 0 < q := mul_pos hg (Real.exp_pos _)
    have zr : z.re = u := (reflectedRay_parts θ q).1
    have zn : ‖z‖ = q := by
      unfold z Z reflectedRay
      rw [norm_mul,norm_real,Real.norm_of_nonneg qp.le,norm_exp,mul_re,neg_re,neg_im,
        ofReal_re,ofReal_im,I_re,I_im,mul_zero,neg_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]
    have fpos : 0 < ‖F t‖ := (f₀ t).trans_le (re_le_norm _)
    rw [norm_mul,norm_inv,norm_mul,show ‖Z t‖ = q from zn,norm_exp,neg_re,zr,inv_mul_eq_div]
    apply (div_le_iff₀ fpos).mpr
    have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cp qp.le) (Real.exp_pos (-u)).le
    have r := (reflected_exponential_bound u).trans ((saddleReflection_re_lower θ q).trans (re_le_norm _))
    nlinarith only [l,r]
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ (Set.univ : Set ℝ)) => (d t).hasDerivWithinAt)
    (fun t (_ : t ∈ (Set.univ : Set ℝ)) => B t) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (mem_univ y) (mem_univ x)
  simpa only [G,Real.norm_eq_abs] using H

end GLZ.PositivePhase
