module

public import GLZ.AiryRay
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Real derivatives of the Airy ray integral. The differential equation
follows by integrating the derivative along the ray. -/

@[expose] public section

namespace GLZ.AirySeries

open Complex Filter MeasureTheory Set Metric
open scoped Topology

private theorem ray_norm : ‖rayDirection‖ = 1 := by
  rw [rayDirection,norm_exp]
  simp [mul_re]

private theorem ray_cube : rayDirection^3 = -(1:ℂ) := by
  rw [rayDirection,← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

noncomputable def rayExponent (x t : ℝ) : ℂ :=
  Complex.ofReal (-(1/3:ℝ)*t^3)+(x:ℂ)*(t:ℂ)*rayDirection

noncomputable def rayIntegrand (n : ℕ) (x t : ℝ) : ℂ :=
  rayDirection^(n+1)*(t:ℂ)^n*Complex.exp (rayExponent x t)

noncomputable def rayJet (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ), rayIntegrand n x t

private theorem real_part_le {x t : ℝ} (ht : 0 ≤ t) :
    (rayExponent x t).re ≤ -(1/3)*t^3+|x| * t := by
  unfold rayExponent
  simp only [add_re,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,zero_add]
  have E := abs_re_le_norm rayDirection
  rw [ray_norm] at E
  have h : x*rayDirection.re ≤ |x| := calc
    _ ≤ |x*rayDirection.re| := le_abs_self _
    _ = |x| * |rayDirection.re| := abs_mul _ _
    _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) E
  linarith only [mul_le_mul_of_nonneg_right h ht]

private theorem cubic_decay_bound {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    -(1/3)*t^3+C*t ≤ C*(1+6*C)-(1/6)*t^3 := by
  by_cases h : t ≤ 1+6*C
  · linarith [mul_le_mul_of_nonneg_left h hC,pow_nonneg ht 3]
  · have t1 : 1 ≤ t := by linarith
    have t6 : 6*C ≤ t := by linarith
    have t2 : t ≤ t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr t1)]
    nlinarith only [mul_le_mul_of_nonneg_right (t6.trans t2) ht,
      mul_nonneg hC (show 0 ≤ 1+6*C by linarith)]

private theorem rayMajorant_integrable (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun t : ℝ => t^n*Real.exp (-(1/3)*t^3+C*t)) (Ioi 0) := by
  let A := C*(1+6*C)
  have I : IntegrableOn (fun t : ℝ => t^n*Real.exp (-(1/6)*t^3)) (Ioi 0) := by
    simpa only [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := (n:ℝ)) (b := 1/6)
        (by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]) (by norm_num) (by norm_num))
  apply (I.const_mul (Real.exp A)).mono'
  · exact (by fun_prop : Continuous (fun t : ℝ => t^n*Real.exp (-(1/3)*t^3+C*t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t)
    change ‖t^n*Real.exp (-(1/3)*t^3+C*t)‖ ≤ Real.exp A*(t^n*Real.exp (-(1/6)*t^3))
    rw [Real.norm_of_nonneg (by positivity)]
    have h : Real.exp (-(1/3)*t^3+C*t) ≤ Real.exp (A+ -(1/6)*t^3) :=
      Real.exp_le_exp.mpr (by simpa only [A,sub_eq_add_neg,neg_mul] using cubic_decay_bound hC ht.le)
    rw [Real.exp_add A (-(1/6)*t^3)] at h
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg ht.le n)).trans_eq (by ring)

private theorem norm_rayIntegrand_le (n : ℕ) {C x t : ℝ} (hC : |x| ≤ C) (ht : 0 < t) :
    ‖rayIntegrand n x t‖ ≤ t^n*Real.exp (-(1/3)*t^3+C*t) := by
  rw [rayIntegrand,norm_mul,norm_mul,norm_pow,norm_pow,ray_norm,one_pow,one_mul,
    norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_exp]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  exact Real.exp_le_exp.mpr ((real_part_le ht.le).trans (by linarith [mul_le_mul_of_nonneg_right hC ht.le]))

private theorem rayIntegrand_integrable (n : ℕ) (x : ℝ) : IntegrableOn (rayIntegrand n x) (Ioi 0) := by
  apply (rayMajorant_integrable n (abs_nonneg x)).mono'
  · exact (by unfold rayIntegrand rayExponent; fun_prop : Continuous (rayIntegrand n x)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t)
    exact norm_rayIntegrand_le n le_rfl ht

private theorem integrand_deriv (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun u => rayIntegrand n u t) (rayIntegrand (n+1) x t) x := by
  have D : HasDerivAt (fun u => rayExponent u t) ((t:ℂ)*rayDirection) x := by
    have h₀ : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
      change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) x
      exact Complex.ofRealCLM.hasDerivAt
    simpa only [rayExponent,one_mul] using
      ((h₀.mul_const (t:ℂ)).mul_const rayDirection).const_add (Complex.ofReal (-(1/3:ℝ)*t^3))
  have h := D.cexp.const_mul (rayDirection^(n+1)*(t:ℂ)^n)
  change HasDerivAt (fun u => rayDirection^(n+1)*(t:ℂ)^n*Complex.exp (rayExponent u t)) _ x
  convert h using 1
  simp only [rayIntegrand,pow_succ]
  ring

theorem rayJet_derivative (n : ℕ) (x : ℝ) : HasDerivAt (rayJet n) (rayJet (n+1) x) x := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let U := ball x 1
  let C := |x|+1
  have openU : U ∈ 𝓝 x := ball_mem_nhds _ one_pos
  have measurable (j : ℕ) (u : ℝ) : AEStronglyMeasurable (rayIntegrand j u) μ :=
    (by unfold rayIntegrand rayExponent; fun_prop : Continuous (rayIntegrand j u)).aestronglyMeasurable
  have hB : ∀ᵐ t ∂μ, ∀ u ∈ U,
      ‖rayIntegrand (n+1) u t‖ ≤ t^(n+1)*Real.exp (-(1/3)*t^3+C*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
      with t (ht : 0 < t) u hu
    have h : |u-x| < 1 := by simpa only [U,mem_ball,Real.dist_eq] using hu
    have p := abs_add_le (u-x) x
    rw [sub_add_cancel] at p
    exact norm_rayIntegrand_le (n+1) (by dsimp [C]; linarith) ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le openU
    (Eventually.of_forall (measurable n)) (rayIntegrand_integrable n x)
    (measurable (n+1) x) hB (rayMajorant_integrable (n+1) (by dsimp [C]; positivity))
    (ae_of_all μ fun t u _ => integrand_deriv n u t)).2

private theorem rayPrimitive_deriv (x t : ℝ) :
    HasDerivAt (fun s => Complex.exp (rayExponent x s))
      (rayIntegrand 2 x t+(x:ℂ)*rayIntegrand 0 x t) t := by
  have D₁ : HasDerivAt (fun t : ℝ => -(1/3:ℝ)*t^3) (-t^2) t := by
    convert ((hasDerivAt_id t).pow 3).const_mul (-(1/3:ℝ)) using 1 <;>
      norm_num [id]; ring
  have D₀ : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) t
    exact Complex.ofRealCLM.hasDerivAt
  have D₂ : HasDerivAt (fun s : ℝ => (x:ℂ)*(s:ℂ)*rayDirection) ((x:ℂ)*rayDirection) t := by
    simpa only [mul_one] using (D₀.const_mul (x:ℂ)).mul_const rayDirection
  have D : HasDerivAt (fun t => Complex.exp (rayExponent x t))
      (Complex.exp (rayExponent x t)*(((-t^2:ℝ):ℂ)+(x:ℂ)*rayDirection)) t :=
    (D₁.ofReal_comp.add D₂).cexp
  convert D using 1
  simp only [rayIntegrand,show (2:ℕ)+1 = 3 by decide,ray_cube,zero_add,pow_one,pow_zero,mul_one,
    ofReal_neg,ofReal_pow]
  ring

private theorem rayPrimitive_limit (x : ℝ) :
    Tendsto (fun t => Complex.exp (rayExponent x t)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun t : ℝ => (-(1/6:ℝ))*t) atTop atBot := by
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/6:ℝ) < 0)
  have e : Tendsto (fun t : ℝ => Real.exp (-(1/6:ℝ)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
  filter_upwards [eventually_ge_atTop (1+6*|x|)] with t ht
  rw [Complex.norm_exp]
  have t1 : 1 ≤ t := by linarith [abs_nonneg x]
  have t6 : 6*|x| ≤ t := by linarith
  have tp : 0 ≤ t := by linarith
  have tt : t ≤ t^2 := by nlinarith [mul_nonneg tp (sub_nonneg.mpr t1)]
  apply Real.exp_le_exp.mpr
  refine (real_part_le tp).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (t6.trans tt) tp,
    mul_le_mul_of_nonneg_right tt tp,tt,t1]

private theorem rayJet_equation (x : ℝ) : rayJet 2 x+(x:ℂ)*rayJet 0 x = -1 := by
  have I : IntegrableOn (fun t => rayIntegrand 2 x t+(x:ℂ)*rayIntegrand 0 x t) (Ioi 0) :=
    (rayIntegrand_integrable 2 x).add ((rayIntegrand_integrable 0 x).const_mul _)
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0:ℝ))
    (fun t _ => rayPrimitive_deriv x t) I (rayPrimitive_limit x)
  simp only [rayExponent,zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,
    ofReal_zero,zero_mul,add_zero,Complex.exp_zero,zero_sub] at H
  rw [integral_add (rayIntegrand_integrable 2 x) ((rayIntegrand_integrable 0 x).const_mul _),
    integral_const_mul] at H
  exact H

private theorem rayValue_eq (x : ℝ) : rayValue x = (rayJet 0 x).im := by
  simp only [rayValue,rayJet,rayIntegrand,rayExponent,zero_add,pow_one,pow_zero,mul_one]

theorem rayValue_derivative (x : ℝ) : HasDerivAt rayValue (rayJet 1 x).im x := by
  have L := Complex.imCLM.hasFDerivAt (x := rayJet 0 x)
  have h := L.comp_hasDerivAt x (rayJet_derivative 0 x)
  simpa only [Complex.imCLM_apply,Function.comp_def,zero_add,← rayValue_eq] using h

theorem rayValue_second_derivative (x : ℝ) : HasDerivAt (deriv rayValue) (-(x*rayValue x)) x := by
  have D : deriv rayValue = fun t => (rayJet 1 t).im := funext fun t => (rayValue_derivative t).deriv
  have L := Complex.imCLM.hasFDerivAt (x := rayJet 1 x)
  have h := L.comp_hasDerivAt x (rayJet_derivative 1 x)
  have s := congrArg Complex.im (rayJet_equation x)
  simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,neg_im,one_im,neg_zero] at s
  have e : (rayJet 2 x).im = -(x*rayValue x) := by rw [rayValue_eq]; linarith
  rw [D,← e]
  simpa only [Complex.imCLM_apply,Function.comp_def] using h

end GLZ.AirySeries
