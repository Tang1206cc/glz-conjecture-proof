module

public import GLZ.Binet
public import GLZ.BinetBound
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds

/-! A global reciprocal Gamma bound with the correct logarithmic power.
The shift by one keeps the Binet integral in its open half-plane. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set GLZ.Binet

private noncomputable def stirlingConstant : ℝ :=
  Real.log (Real.sqrt Real.pi)+Real.log 2/2

private noncomputable def stirlingOffset (z : ℂ) : ℝ :=
  -(z.im*(1+z).arg)-(1+z).re+stirlingConstant+(moment 0 (1+z)).re

private theorem norm_shift_bounds {z : ℂ} (h : 0 ≤ z.re) :
    1 ≤ ‖1+z‖ ∧ ‖z‖ ≤ ‖1+z‖ ∧ ‖1+z‖ ≤ 1+‖z‖ := by
  refine ⟨?_,?_,(norm_add_le (1:ℂ) z).trans_eq (by rw [norm_one])⟩
  · have p := re_le_norm (1+z)
    rw [add_re,one_re] at p
    linarith
  · apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    nlinarith

private theorem gamma_norm_shifted {z : ℂ} (h : 0 ≤ z.re) :
    ‖Gamma (1+z)‖ = Real.exp ((z.re+1/2)*Real.log ‖1+z‖+stirlingOffset z) := by
  let w := (1:ℂ)+z
  have wr : 0 < w.re := by dsimp [w]; linarith
  have wn : w ≠ 0 := fun e => wr.ne' (by rw [e,zero_re])
  have wp := norm_pos_iff.mpr wn
  have e := gamma_add_one_binet wr
  rw [Gamma_add_one w wn] at e
  have H := congrArg (fun q : ℂ => ‖q‖) e
  rw [norm_mul,norm_exp] at H
  change ‖w‖*‖Gamma w‖ =
    Real.exp (((w+1/2)*Complex.log w-w+(stirlingConstant:ℂ)+moment 0 w).re) at H
  have q : ‖Gamma w‖ =
      Real.exp (((w+1/2)*Complex.log w-w+(stirlingConstant:ℂ)+moment 0 w).re) / ‖w‖ :=
    (eq_div_iff wp.ne').mpr (by rw [mul_comm]; exact H)
  change ‖Gamma w‖ = Real.exp ((z.re+1/2)*Real.log ‖w‖+stirlingOffset z)
  have v := Real.exp_sub (((w+1/2)*Complex.log w-w+(stirlingConstant:ℂ)+moment 0 w).re)
    (Real.log ‖w‖)
  rw [Real.exp_log wp] at v
  rw [q, ← v]
  congr 1
  dsimp [stirlingOffset,w]
  simp only [add_re, mul_re, one_re, add_im, one_im, zero_add,
    Complex.log_re, Complex.log_im, show (1/2:ℂ).re = 1/2 by norm_num,
    show (1/2:ℂ).im = 0 by norm_num, add_zero]
  ring

private theorem abs_offset_le {z : ℂ} (h : 0 ≤ z.re) :
    |stirlingOffset z| ≤ 3*‖z‖+(2+|stirlingConstant|) := by
  have wp : 0 < (1+z).re := by rw [add_re,one_re]; linarith
  have arg_le : |(1+z).arg| ≤ 2 := (abs_arg_lt_pi_div_two_iff.mpr (Or.inl wp)).le.trans
    (by linarith [Real.pi_lt_d2])
  have b := norm_mul_moment_zero wp
  rw [norm_mul] at b
  have c : ‖moment 0 (1+z)‖ ≤ 1/6 :=
    (le_mul_of_one_le_left (norm_nonneg _) (norm_shift_bounds h).1).trans b
  have a : |z.im*(1+z).arg| ≤ 2*‖z‖ := by
    rw [abs_mul, mul_comm (2:ℝ)]
    exact mul_le_mul (abs_im_le_norm _) arg_le (abs_nonneg _) (norm_nonneg _)
  have m := (abs_re_le_norm _).trans c
  have v := (re_le_norm z)
  unfold stirlingOffset
  rw [add_re,one_re,abs_le]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp m).1,(abs_le.mp m).2,
    le_abs_self stirlingConstant,neg_abs_le stirlingConstant]

private theorem gamma_upper {z : ℂ} (h : 0 ≤ z.re) :
    ‖Gamma (1+z)‖ ≤ Real.exp (2+|stirlingConstant|)*Real.exp (4*‖z‖)*(1+‖z‖)^z.re := by
  have wp : 0 < ‖1+z‖ := zero_lt_one.trans_le (norm_shift_bounds h).1
  have sp : 0 < 1+‖z‖ := by positivity
  have l := Real.log_le_log wp (norm_shift_bounds h).2.2
  have w := Real.log_le_sub_one_of_pos sp
  have t := mul_le_mul_of_nonneg_left l (show 0 ≤ z.re+1/2 by linarith)
  have mo := (abs_le.mp (abs_offset_le h)).2
  rw [gamma_norm_shifted h, Real.rpow_def_of_pos sp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [norm_nonneg z]

private theorem gamma_inverse_upper {z : ℂ} (h : 0 ≤ z.re) :
    ‖(Gamma (1+z))⁻¹‖ ≤ Real.exp (2+|stirlingConstant|)*Real.exp (4*‖z‖)*(1+‖z‖)^(-z.re) := by
  have hb := norm_shift_bounds h
  have wp : 0 < ‖1+z‖ := zero_lt_one.trans_le hb.1
  have sp : 0 < 1+‖z‖ := by positivity
  have l1 := Real.log_nonneg hb.1
  have l2 := Real.log_le_log sp (show 1+‖z‖ ≤ 2*‖1+z‖ by linarith [hb.1,hb.2.1])
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) wp.ne'] at l2
  have s := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have b := mul_le_mul_of_nonneg_left (show Real.log (1+‖z‖) ≤ 1+Real.log ‖1+z‖ by linarith) h
  have mo := (abs_le.mp (abs_offset_le h)).1
  rw [norm_inv,gamma_norm_shifted h, ← Real.exp_neg, Real.rpow_def_of_pos sp, ← Real.exp_add,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [re_le_norm z]

private theorem reciprocal_gamma_reflection {z : ℂ} (h : 0 ≤ z.re) (hn : z ≠ 0) :
    (Gamma (1-z))⁻¹ = Gamma (1+z)*(Complex.sin ((Real.pi:ℂ)*z)/((Real.pi:ℂ)*z)) := by
  have wr : 0 < (z+1).re := by rw [add_re,one_re]; linarith
  have gn : Gamma z ≠ 0 := by
    have e := Gamma_ne_zero_of_re_pos wr
    rwa [Gamma_add_one z hn, mul_ne_zero_iff, and_iff_right hn] at e
  have r := Gamma_mul_Gamma_one_sub z
  have e : Gamma (1-z) = (Gamma z)⁻¹*((Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*z)) :=
    (eq_inv_mul_iff_mul_eq₀ gn).mpr r
  have pn : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [e,mul_inv_rev,inv_inv,inv_div,add_comm 1 z,Gamma_add_one z hn]
  field_simp [pn]

private theorem norm_sine_bound (z : ℂ) : ‖Complex.sin ((Real.pi:ℂ)*z)‖ ≤ Real.exp (4*‖z‖) := by
  let w := (Real.pi:ℂ)*z
  have b (u : ℂ) (hn : ‖u‖ ≤ 4*‖z‖) : ‖Complex.exp u‖ ≤ Real.exp (4*‖z‖) :=
    (Complex.norm_exp u).trans_le (Real.exp_le_exp.mpr ((re_le_norm u).trans hn))
  have pw : ‖w*I‖ ≤ 4*‖z‖ := by
    simp only [w,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (norm_nonneg _)
  have p := b (w*I) pw
  have n := b (-(w*I)) (by simpa only [norm_neg] using pw)
  change ‖Complex.sin w‖ ≤ _
  unfold Complex.sin
  simp only [norm_div,norm_mul,norm_I,mul_one,norm_ofNat]
  have q := norm_sub_le (Complex.exp (-w*I)) (Complex.exp (w*I))
  have n' : ‖Complex.exp (-w*I)‖ ≤ Real.exp (4*‖z‖) := by simpa only [neg_mul] using n
  linarith

/-- The reciprocal Gamma factor after reflection grows with the real power
of the modulus shown here. The constant is independent of the argument. -/
theorem reciprocal_gamma_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖(Gamma (1-w))⁻¹‖ ≤
      C*Real.exp (8*‖w‖)*(1+‖w‖)^w.re := by
  let f (w : ℂ) : ℝ := ‖(Gamma (1-w))⁻¹‖
  have c : Continuous f :=
    (differentiable_one_div_Gamma.continuous.comp (continuous_const.sub continuous_id)).norm
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image c.continuousOn
  let E := Real.exp (2+|stirlingConstant|)
  let C := max E D
  have ep : 0 < E := Real.exp_pos _
  have cp : 0 < C := ep.trans_le (le_max_left _ _)
  refine ⟨C, cp, fun w => ?_⟩
  have pos : 0 < 1+‖w‖ := by positivity
  have pow : 0 ≤ (1+‖w‖)^w.re := Real.rpow_nonneg pos.le _
  by_cases n : w.re ≤ 0
  · have h := gamma_inverse_upper (show 0 ≤ (-w).re by simpa only [neg_re,neg_nonneg])
    simp only [sub_eq_add_neg, norm_neg, neg_re, neg_neg] at h ⊢
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_right _ pow
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by linarith [norm_nonneg w]))
      (Real.exp_pos _).le cp.le
  have r : 0 ≤ w.re := (lt_of_not_ge n).le
  by_cases s : ‖w‖ ≤ 1
  · have m : f w ≤ D := hD ⟨w,by simpa [Metric.mem_closedBall,dist_zero_right] using s,rfl⟩
    calc
      _ ≤ C := m.trans (le_max_right _ _)
      _ ≤ C*Real.exp (8*‖w‖) :=
        le_mul_of_one_le_right cp.le (Real.one_le_exp (by positivity))
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by linarith [norm_nonneg w]) r)
  · have wn : w ≠ 0 := fun e => s (by simp [e])
    have p : 1 ≤ ‖(Real.pi:ℂ)*w‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_d2]) (le_of_not_ge s)
    have t : ‖Complex.sin ((Real.pi:ℂ)*w)/((Real.pi:ℂ)*w)‖ ≤ Real.exp (4*‖w‖) := by
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) p).trans (norm_sine_bound w)
    rw [reciprocal_gamma_reflection r wn,norm_mul]
    calc
      _ ≤ (E*Real.exp (4*‖w‖)*(1+‖w‖)^w.re)*Real.exp (4*‖w‖) :=
        mul_le_mul (gamma_upper r) t (norm_nonneg _) (by positivity)
      _ = E*Real.exp (8*‖w‖)*(1+‖w‖)^w.re := by
        rw [show (8:ℝ)*‖w‖ = 4*‖w‖+4*‖w‖ by ring,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) pow

end GLZ.ExteriorGamma
