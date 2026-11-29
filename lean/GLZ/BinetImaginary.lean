module

public import GLZ.BinetScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Euler reflection gives the exact modulus of a ratio of Stirling
remainders on the imaginary axis. -/

@[expose] public section

namespace GLZ.Binet

open Complex
open scoped ComplexConjugate

private theorem norm_Gamma_one_add_imaginary_sq {t : ℝ} (ht : 0 < t) :
    ‖Gamma (1+I*(t:ℂ))‖^2 = Real.pi*t/Real.sinh (Real.pi*t) := by
  let s := I*(t:ℂ)
  have sn : s ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne')
  have P : 0 < Real.sinh (Real.pi*t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have c : conj (1+s) = 1-s := by simp only [s,map_add,map_mul,map_one,conj_I,conj_ofReal,neg_mul,sub_eq_add_neg]
  have S : Complex.sin ((Real.pi:ℂ)*s) = I*(Real.sinh (Real.pi*t):ℂ) := by
    rw [show (Real.pi:ℂ)*s = ((Real.pi*t:ℝ):ℂ)*I by unfold s; push_cast; ring,
      Complex.sin_mul_I,← ofReal_sinh,mul_comm]
  have E := Gamma_mul_Gamma_one_sub s
  have G : Gamma (1+s) = s*Gamma s := by rw [add_comm 1]; exact Gamma_add_one s sn
  have H : Gamma (1+s)*conj (Gamma (1+s)) = ((Real.pi*t/Real.sinh (Real.pi*t):ℝ):ℂ) := by
    rw [← Gamma_conj,c,G,mul_assoc,E,S,ofReal_div,ofReal_mul]
    unfold s
    field_simp [I_ne_zero,ofReal_ne_zero.mpr P.ne'] <;> ring
  have h := congrArg Complex.re H
  rw [Complex.mul_conj,ofReal_re,ofReal_re,Complex.normSq_eq_norm_sq] at h
  exact h

private theorem scaleExponent_imaginary_re (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (scaleExponent a b (I*(t:ℂ))).re = -t*(a-b)*(Real.pi/2) := by
  have h : (I*(t:ℂ)).arg = Real.pi/2 := by rw [arg_mul_real ht,arg_I]
  unfold scaleExponent
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,
    sub_im,add_im,one_im,log_im,h,one_mul,zero_sub]
  ring

theorem norm_scaleStirling_imaginary_sq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ‖scaleStirling a b (I*(t:ℂ))‖^2 =
      (1-Real.exp (-2*Real.pi*b*t))/(1-Real.exp (-2*Real.pi*a*t)) := by
  let u := Real.pi*a*t
  let v := Real.pi*b*t
  have up : 0 < u := by unfold u; positivity
  have vp : 0 < v := by unfold v; positivity
  have su : 0 < Real.sinh u := Real.sinh_pos_iff.mpr up
  have sv : 0 < Real.sinh v := Real.sinh_pos_iff.mpr vp
  have A : (a:ℂ)*(I*(t:ℂ)) = I*((a*t:ℝ):ℂ) := by push_cast; ring
  have B : (b:ℂ)*(I*(t:ℂ)) = I*((b*t:ℝ):ℂ) := by push_cast; ring
  have F (x : ℝ) : (Real.sinh x)=Real.exp x*(1-Real.exp (-2*x))/2 := by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add,show x+ -2*x = -x by ring]
  have D : 0 < 1-Real.exp (-2*u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [up]))
  unfold scaleStirling
  rw [norm_mul,norm_mul,norm_div,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,mul_pow,div_pow,Real.sq_sqrt (div_nonneg hb.le ha.le),A,B,
    norm_Gamma_one_add_imaginary_sq (mul_pos ha ht),
    norm_Gamma_one_add_imaginary_sq (mul_pos hb ht),norm_exp,neg_re,scaleExponent_imaginary_re a b ht]
  rw [show Real.pi*(a*t) = u by unfold u; ring,show Real.pi*(b*t) = v by unfold v; ring]
  rw [pow_two,← Real.exp_add,show -(-t*(a-b)*(Real.pi/2))+ -(-t*(a-b)*(Real.pi/2)) = u-v by
    unfold u v; ring]
  have K : b/a*(u/Real.sinh u/(v/Real.sinh v))*Real.exp (u-v) =
      Real.sinh v/Real.sinh u*Real.exp (u-v) := by
    field_simp [ha.ne',hb.ne',su.ne',sv.ne',vp.ne']
    unfold u v
    ring
  rw [K,F v,F u,Real.exp_sub]
  rw [show -2*Real.pi*b*t = -2*v by unfold v; ring,
    show -2*Real.pi*a*t = -2*u by unfold u; ring]
  field_simp [D.ne',Real.exp_ne_zero u,Real.exp_ne_zero v]

theorem norm_scaleStirling_imaginary_le_one {a b t : ℝ} (hb : 0 < b) (hba : b ≤ a) (ht : 0 < t) :
    ‖scaleStirling a b (I*(t:ℂ))‖ ≤ 1 := by
  have ha := hb.trans_le hba
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_scaleStirling_imaginary_sq ha hb ht,one_pow]
  have ap : 0 < 2*Real.pi*a*t := by positivity
  apply (div_le_one (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [ap])))).mpr
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba (show 0 ≤ 2*Real.pi by positivity)) ht.le]

theorem norm_scaleStirling_imaginary_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ‖scaleStirling a b (I*(t:ℂ))‖ ≤ 1+(Real.sqrt (2*Real.pi*a*t))⁻¹ := by
  let x := 2*Real.pi*a*t
  have xp : 0 < x := by unfold x; positivity
  have D : 0 < 1-Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos xp))
  have E : (1+x)*Real.exp (-x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,add_comm x 1] at h
    exact h
  have Q : (1-Real.exp (-x))⁻¹ ≤ 1+x⁻¹ := by
    have h : x/(1+x) ≤ 1-Real.exp (-x) := by
      apply (div_le_iff₀ (by positivity : 0 < 1+x)).mpr
      nlinarith only [E]
    exact (inv_anti₀ (div_pos xp (by positivity)) h).trans_eq (by field_simp [xp.ne']; ring)
  have H : x⁻¹ = ((Real.sqrt x)⁻¹)^2 := by rw [inv_pow,Real.sq_sqrt xp.le]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_scaleStirling_imaginary_sq ha hb ht]
  rw [show -2*Real.pi*a*t = -x by unfold x; ring]
  change (1-Real.exp (-2*Real.pi*b*t))/(1-Real.exp (-x)) ≤ (1+(Real.sqrt x)⁻¹)^2
  have B : (1-Real.exp (-2*Real.pi*b*t))/(1-Real.exp (-x)) ≤ (1-Real.exp (-x))⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) D.le
  have R := B.trans Q
  rw [H] at R
  nlinarith only [R,inv_nonneg.mpr (Real.sqrt_nonneg x)]

theorem norm_scaleStirling_imaginary_le_sqrt_inv {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 1 ≤ 2*Real.pi*a) (ht : 0 < t) :
    ‖scaleStirling a b (I*(t:ℂ))‖ ≤ 1+(Real.sqrt t)⁻¹ := by
  have e : t ≤ 2*Real.pi*a*t := le_mul_of_one_le_left ht.le hs
  exact (norm_scaleStirling_imaginary_le ha hb ht).trans
    (add_le_add_right (inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt e)) 1)

end GLZ.Binet
