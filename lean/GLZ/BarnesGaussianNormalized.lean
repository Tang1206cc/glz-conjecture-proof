module

public import GLZ.BarnesGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-! Normalize by the exact complex Gaussian and bound the resulting
error on rays whose real projection is at least three tenths. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.RationalIntervals

noncomputable def barnesGaussianNormalized (B Y : ℝ) (w : ℂ) : ℂ :=
  (((barnesCurvature B Y:ℂ)*w)^(1/2:ℂ)/(Real.sqrt (2*Real.pi):ℂ))*barnesSaddleIntegral B Y w

private theorem complex_gaussian_half {z : ℂ} (zp : 0 < z.re) :
    (∫ u : ℝ, Complex.exp (-z*((u^2/2:ℝ):ℂ))) = (Real.sqrt (2*Real.pi):ℂ)/z^(1/2:ℂ) := by
  have h : 0 < (z/2).re := by
    rw [div_eq_mul_inv,show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ) by norm_num,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    positivity
  have zn : z ≠ 0 := fun e => zp.ne' (by rw [e,zero_re])
  have e (u : ℝ) : -z*((u^2/2:ℝ):ℂ) = -(z/2)*(u:ℂ)^2 := by push_cast; ring
  simp_rw [e]
  rw [integral_gaussian_complex h,show (Real.pi:ℂ)/(z/2) = ((2*Real.pi:ℝ):ℂ)*z⁻¹ by
    push_cast; field_simp [zn]]
  have R : 0 < 2*Real.pi := by positivity
  rw [Complex.mul_cpow (by simpa only [arg_ofReal_of_nonneg R.le,zero_add] using (z⁻¹).arg_mem_Ioc),
    Complex.inv_cpow _ _ (arg_lt_pi_iff.mpr (Or.inl zp.le)).ne,
    show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,← ofReal_cpow R.le,← Real.sqrt_eq_rpow]
  exact (div_eq_mul_inv _ _).symm

theorem barnesSaddleIntegral_eq_gaussianNormalized (B : ℝ) {Y : ℝ} (hY : 0 < Y)
    {w : ℂ} (hw : 0 < w.re) :
    let z := (barnesCurvature B Y:ℂ)*w
    barnesSaddleIntegral B Y w = (Real.sqrt (2*Real.pi):ℂ)/z^(1/2:ℂ)*barnesGaussianNormalized B Y w := by
  let A := barnesCurvature B Y
  let z := (A:ℂ)*w
  have ap : 0 < A := by unfold A barnesCurvature; positivity
  have zp : 0 < z.re := by simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ap hw
  have z₀ : z ≠ 0 := fun h => zp.ne' (by rw [h,zero_re])
  have n : z^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr z₀
  have P : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  change _ = (Real.sqrt (2*Real.pi):ℂ)/z^(1/2:ℂ)*_
  unfold barnesGaussianNormalized
  change _ = (Real.sqrt (2*Real.pi):ℂ)/z^(1/2:ℂ)*(z^(1/2:ℂ)/(Real.sqrt (2*Real.pi):ℂ)*_)
  field_simp [P,n]

private theorem barnesGaussianNormalized_error_raw {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 < Y) {w : ℂ}
    (hw : 0 < w.re) :
    let z := (barnesCurvature B Y:ℂ)*w
    ‖barnesGaussianNormalized B Y w-1‖ ≤
      Real.sqrt ‖z‖/Real.sqrt (2*Real.pi)*
        ((9/40)*‖z‖/(((5/12)*z.re)^2)+4*Real.exp (-z.re/10)/((39/100)*z.re)) := by
  let A := barnesCurvature B Y
  let z := (A:ℂ)*w
  let K := z^(1/2:ℂ)/(Real.sqrt (2*Real.pi):ℂ)
  let J := ∫ u : ℝ, Complex.exp (-z*((u^2/2:ℝ):ℂ))
  have A₀ : 0 < A := by unfold A barnesCurvature; positivity
  have zp : 0 < z.re := by simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos A₀ hw
  have z₀ : z ≠ 0 := fun h => zp.ne' (by rw [h,zero_re])
  have n : z^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr z₀
  have P₀ : 0 < Real.sqrt (2*Real.pi) := by positivity
  have E : K*J = 1 := by
    unfold K J
    rw [complex_gaussian_half zp]
    field_simp [n,ofReal_ne_zero.mpr P₀.ne']
  have E₁ := norm_barnesSaddleIntegral_sub_gaussian hB hY hw
  change ‖barnesSaddleIntegral B Y w-J‖ ≤ _ at E₁
  change ‖K*barnesSaddleIntegral B Y w-1‖ ≤ _
  rw [← E,← mul_sub,norm_mul]
  have U : ‖K‖ = Real.sqrt ‖z‖/Real.sqrt (2*Real.pi) := by
    unfold K
    rw [norm_div,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,norm_cpow_real,← Real.sqrt_eq_rpow,
      norm_real,Real.norm_of_nonneg P₀.le]
  exact (mul_le_mul_of_nonneg_left E₁ (norm_nonneg K)).trans_eq (by rw [U])

theorem barnesGaussianNormalized_error {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 < Y) {w : ℂ}
    (hw : 0 < w.re) (hc : (3/10)*‖w‖ ≤ w.re) :
    let z := (barnesCurvature B Y:ℂ)*w
    ‖barnesGaussianNormalized B Y w-1‖ ≤
      (72/5+(4000/117)*Real.exp (-z.re/10))/(Real.sqrt (2*Real.pi)*Real.sqrt ‖z‖) := by
  let A := barnesCurvature B Y
  let z := (A:ℂ)*w
  let R := ‖z‖
  let U := Real.sqrt R
  let V := Real.sqrt (2*Real.pi)
  let d := (5/12)*z.re
  have ap : 0 < A := by unfold A barnesCurvature; positivity
  have zp : 0 < z.re := by simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ap hw
  have rp : 0 < R := zp.trans_le (re_le_norm z)
  have dp : 0 < d := by unfold d; positivity
  have up : 0 < U := Real.sqrt_pos.mpr rp
  have vp : 0 < V := by unfold V; positivity
  have R₀ : (3/10)*R ≤ z.re := by
    unfold R z
    simp only [norm_mul,norm_real,Real.norm_of_nonneg ap.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hc ap.le]
  have e : (9/40)*R/(d^2) ≤ (72/5)/R := by
    apply (div_le_div_iff₀ (pow_pos dp _) rp).mpr
    have k : R/8 ≤ d := by unfold d; linarith only [R₀]
    have K := pow_le_pow_left₀ (by positivity : 0 ≤ R/8) k 2
    nlinarith only [K]
  have f : 4/((39/100)*z.re) ≤ (4000/117)/R := by
    apply (div_le_div_iff₀ (by positivity) rp).mpr
    linarith only [R₀]
  have E := mul_le_mul_of_nonneg_right f (Real.exp_pos (-z.re/10)).le
  apply (barnesGaussianNormalized_error_raw hB hY hw).trans
  change U/V*((9/40)*R/(d^2)+4*Real.exp (-z.re/10)/((39/100)*z.re)) ≤ _
  have k : U*U = R := by rw [← pow_two]; exact Real.sq_sqrt rp.le
  calc
    _ ≤ U/V*((72/5)/R+((4000/117)/R)*Real.exp (-z.re/10)) :=
      mul_le_mul_of_nonneg_left (add_le_add e (by simpa only [div_mul_eq_mul_div] using E))
        (div_nonneg up.le vp.le)
    _ = (72/5+(4000/117)*Real.exp (-z.re/10))/(V*U) := by
      rw [← k]
      field_simp [up.ne',vp.ne'] <;> ring

private theorem sqrt_two_pi_ge : 5/2 ≤ Real.sqrt (2*Real.pi) := by
  apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
  linarith only [Real.pi_gt_d2]

theorem barnesGaussianNormalized_error_high {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 < Y) {w : ℂ}
    (hw : 0 < w.re) (hc : (3/10)*‖w‖ ≤ w.re)
    (hh : 128 ≤ ‖(barnesCurvature B Y:ℂ)*w‖) :
    ‖barnesGaussianNormalized B Y w-1‖ ≤ 11/20 := by
  let z := (barnesCurvature B Y:ℂ)*w
  have ap : 0 < barnesCurvature B Y := by unfold barnesCurvature; positivity
  have R₀ : (3/10)*‖z‖ ≤ z.re := by
    unfold z
    simp only [norm_mul,norm_real,Real.norm_of_nonneg ap.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hc ap.le]
  have E : Real.exp (-z.re/10) ≤ 1/40 := by
    have L : -z.re/10 ≤ -(96/25:ℝ) := by linarith only [R₀,hh]
    refine (Real.exp_le_exp.mpr L).trans ?_
    have e : Real.exp (-(48/25:ℝ)) ≤ 3/20 := by
      have p := (expHornerBound_contains (q := -(48/25)) (by decide +kernel)).2
      have u : (expHornerBound (-(48/25))).upper ≤ (3/20:ℚ) := by decide +kernel
      have U := (Rat.cast_le (K := ℝ)).mpr u
      push_cast at p U
      exact p.trans U
    have h := pow_le_pow_left₀ (Real.exp_pos _).le e 2
    rw [pow_two (Real.exp _),← Real.exp_add,show -(48/25:ℝ)+ -(48/25) = -(96/25) by norm_num] at h
    exact h.trans (by norm_num)
  have U : (113/10:ℝ) ≤ Real.sqrt ‖z‖ := by
    apply (Real.le_sqrt (by norm_num) (norm_nonneg _)).mpr
    linarith only [hh]
  apply (barnesGaussianNormalized_error hB hY hw hc).trans
  apply (div_le_iff₀ (by have h := sqrt_two_pi_ge; positivity)).mpr
  have F := mul_le_mul sqrt_two_pi_ge U (by norm_num) (Real.sqrt_nonneg _)
  nlinarith only [F,mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ 4000/117)]

theorem barnesGaussianNormalized_norm_le {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 < Y) {w : ℂ}
    (hw : 0 < w.re) (hc : (3/10)*‖w‖ ≤ w.re) :
    ‖barnesGaussianNormalized B Y w‖ ≤ 1+20/(Real.sqrt ‖(barnesCurvature B Y:ℂ)*w‖) := by
  let z := (barnesCurvature B Y:ℂ)*w
  let U := Real.sqrt ‖z‖
  have ap : 0 < barnesCurvature B Y := by unfold barnesCurvature; positivity
  have zp : 0 < z.re := by
    simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ap hw
  have up : 0 < U := Real.sqrt_pos.mpr (zp.trans_le (re_le_norm z))
  have E : Real.exp (-z.re/10) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [zp])
  have T := barnesGaussianNormalized_error hB hY hw hc
  have H := norm_add_le (barnesGaussianNormalized B Y w-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at H
  have R : (72/5+(4000/117)*Real.exp (-z.re/10))/(Real.sqrt (2*Real.pi)*U) ≤ 20/U := by
    apply (div_le_div_iff₀ (by positivity) up).mpr
    have n : 72/5+(4000/117)*Real.exp (-z.re/10) ≤ 20*Real.sqrt (2*Real.pi) := by
      linarith only [sqrt_two_pi_ge,mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ 4000/117)]
    nlinarith only [mul_le_mul_of_nonneg_right n up.le]
  change ‖barnesGaussianNormalized B Y w‖ ≤ 1+20/U
  linarith only [H,T.trans R]

end GLZ.WaveNodes
