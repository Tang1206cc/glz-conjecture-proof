module

public import GLZ.BesselExponentialIntegral
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A holomorphic integral for twice the modified Bessel function.
Its two real coordinates are linked by translation in the integration variable. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric MeasureTheory

noncomputable def besselCoshDensity (ν z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (ν*(u:ℂ)-z*(Real.cosh u:ℂ))

noncomputable def besselCoshIntegral (ν z : ℂ) : ℂ :=
  ∫ u : ℝ, besselCoshDensity ν z u

private theorem cosh_sq_lower (u : ℝ) : u^2/4 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  rcases le_total 0 u with hu | hu
  · linarith only [Real.quadratic_le_exp_of_nonneg hu,Real.exp_pos (-u),hu]
  · have e := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hu)
    rw [neg_sq] at e
    linarith only [e,Real.exp_pos u,hu]

private theorem besselCosh_gaussian_bound {ν z : ℂ} {L r : ℝ} (hr : 0 < r)
    (hn : |ν.re| ≤ L) (hz : r ≤ z.re) (u : ℝ) :
    ‖besselCoshDensity ν z u‖ ≤ Real.exp (2*L^2/r)*Real.exp (-(r/8)*u^2) := by
  have hL := (abs_nonneg ν.re).trans hn
  have a : ν.re*u ≤ L*|u| := calc
    _ ≤ |ν.re*u| := le_abs_self _
    _ = |ν.re| * |u| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have b : L*|u| ≤ 2*L^2/r+(r/8)*u^2 := by
    apply (mul_le_mul_iff_of_pos_right hr).mp
    have eq : (2*L^2/r+(r/8)*u^2)*r = 2*L^2+(r*|u|)^2/8 := by
      rw [mul_pow,sq_abs]
      field_simp [hr.ne'] <;> ring
    rw [eq]
    nlinarith only [sq_nonneg (L-r*|u|/4)]
  have c : r*(u^2/4) ≤ z.re*Real.cosh u :=
    mul_le_mul hz (cosh_sq_lower u) (by positivity) (hr.le.trans hz)
  unfold besselCoshDensity
  rw [norm_exp,← Real.exp_add,Real.exp_le_exp,sub_re,mul_re,mul_re,ofReal_re,ofReal_re,
    ofReal_im,ofReal_im,mul_zero,mul_zero,sub_zero,sub_zero]
  linarith only [a,b,c]

theorem besselCoshDensity_integrable (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (besselCoshDensity ν z) := by
  let B (u : ℝ) := Real.exp (2*|ν.re|^2/z.re)*Real.exp (-(z.re/8)*u^2)
  have i : Integrable B := (integrable_exp_neg_mul_sq (by positivity : 0 < z.re/8)).const_mul _
  have C : Continuous (besselCoshDensity ν z) := by unfold besselCoshDensity; fun_prop
  exact i.mono' C.aestronglyMeasurable
    (Eventually.of_forall (besselCosh_gaussian_bound hz le_rfl le_rfl))

theorem besselCoshIntegral_differentiable_order {z : ℂ} (hz : 0 < z.re) (ν : ℂ) :
    DifferentiableAt ℂ (fun w => besselCoshIntegral w z) ν := by
  let δ : ℝ := 1/2
  let M := ‖ν‖+1
  let B (u : ℝ) := Real.exp (2*M^2/z.re)*Real.exp (-(z.re/8)*u^2)
  have i : Integrable B := (integrable_exp_neg_mul_sq (by positivity : 0 < z.re/8)).const_mul _
  have H (v : ℂ) : Continuous (besselCoshDensity v z) := by unfold besselCoshDensity; fun_prop
  unfold besselCoshIntegral
  apply differentiableAt_integral_of_dominated_holomorphic (show 0 < δ by norm_num [δ])
    (fun v _ => (H v).aestronglyMeasurable) _ _ i
  · filter_upwards with u v _
    unfold besselCoshDensity
    fun_prop
  · filter_upwards with u v hv
    have D : ‖v-ν‖ < 1 := by simpa only [mem_ball,dist_eq_norm,δ,show (2:ℝ)*(1/2) = 1 by norm_num] using hv
    have hi : |v.re| ≤ M := calc
      _ ≤ ‖v‖ := abs_re_le_norm _
      _ ≤ ‖v-ν‖+‖ν‖ := by simpa only [sub_add_cancel] using norm_add_le (v-ν) ν
      _ ≤ _ := by unfold M; linarith only [D]
    exact besselCosh_gaussian_bound hz hi le_rfl u

theorem besselCoshIntegral_differentiable_argument (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (besselCoshIntegral ν) z := by
  let r := z.re/2
  let δ := z.re/4
  let M := |ν.re|
  let B (u : ℝ) := Real.exp (2*M^2/r)*Real.exp (-(r/8)*u^2)
  have rp : 0 < r := by unfold r; positivity
  have dp : 0 < δ := by unfold δ; positivity
  have i : Integrable B := (integrable_exp_neg_mul_sq (by positivity : 0 < r/8)).const_mul _
  have H (v : ℂ) : Continuous (besselCoshDensity ν v) := by unfold besselCoshDensity; fun_prop
  unfold besselCoshIntegral
  apply differentiableAt_integral_of_dominated_holomorphic dp (fun v _ => (H v).aestronglyMeasurable) _ _ i
  · filter_upwards with u v _
    unfold besselCoshDensity
    fun_prop
  · filter_upwards with u v hv
    have d : ‖v-z‖ < 2*δ := by simpa only [mem_ball,dist_eq_norm] using hv
    have e := neg_le_of_abs_le (abs_re_le_norm (v-z))
    rw [sub_re] at e
    have h : r ≤ v.re := by unfold r δ at *; linarith only [d,e]
    exact besselCosh_gaussian_bound rp le_rfl h u

theorem besselCoshIntegral_ofReal (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselCoshIntegral (ν:ℂ) (z:ℂ) =
      ((((z/2)^(-ν))*besselExponentialIntegral ν ((z/2)^2):ℝ):ℂ) := by
  let v := z/2
  let F (u : ℝ) := Real.exp (ν*u-z*Real.cosh u)
  let H := besselExponentialDensity ν (v^2)
  have vp : 0 < v := by unfold v; positivity
  have eq (u : ℝ) : H (u+Real.log v) = v^ν*F u := by
    unfold H besselExponentialDensity F
    rw [show Real.exp (u+Real.log v) = Real.exp u*v by rw [Real.exp_add,Real.exp_log vp],
      show Real.exp (-(u+Real.log v)) = Real.exp (-u)/v by
        rw [neg_add_rev,add_comm,← sub_eq_add_neg,Real.exp_sub,Real.exp_log vp],
      Real.rpow_def_of_pos vp,← Real.exp_add]
    congr 1
    rw [Real.cosh_eq,show z = 2*v by unfold v; ring]
    field_simp [vp.ne'] <;> ring
  have e : besselExponentialIntegral ν (v^2) = v^ν*(∫ u : ℝ, F u) := by
    change (∫ u : ℝ, H u) = _
    rw [← integral_const_mul]
    calc
      _ = ∫ u : ℝ, H (u+Real.log v) := by
        simpa only [add_comm (Real.log v)] using
          (integral_add_left_eq_self (μ := volume) (f := H) (Real.log v)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall eq)
  have e' : (∫ u : ℝ, F u) = v^(-ν)*besselExponentialIntegral ν (v^2) := by
    rw [e,← mul_assoc,← Real.rpow_add vp,neg_add_cancel,Real.rpow_zero,one_mul]
  have cast (u : ℝ) : besselCoshDensity (ν:ℂ) (z:ℂ) u = (F u:ℂ) := by
    simp only [besselCoshDensity,F,ofReal_exp,ofReal_sub,ofReal_mul]
  unfold besselCoshIntegral
  simp_rw [cast]
  rw [integral_complex_ofReal,e'] <;> rfl

end GLZ.WaveNodes
