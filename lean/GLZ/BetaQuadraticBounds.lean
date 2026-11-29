module

public import GLZ.BetaStationary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform bounds on the entire quadratic factor and its derivative
give a disk on which the normalized Beta time can be inverted. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

private theorem exp_argument_bound {g x : ℝ} (hg : 0 ≤ g) (hx : x ∈ Icc (0:ℝ) 1) (w : ℂ) :
    Real.exp ‖(g:ℂ)*w*(x:ℂ)‖ ≤ Real.exp (g*‖w‖) := by
  simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hg,abs_of_nonneg hx.1]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (mul_nonneg hg (norm_nonneg _)) hx.2)

private theorem norm_integral_on_unit {F : ℝ → ℂ} (cF : Continuous F) {C : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, ‖F x‖ ≤ C*x^2) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ C/3 := by
  have c : Continuous (fun x : ℝ => C*x^2) := by fun_prop
  calc
    _ ≤ ∫ x in (0:ℝ)..1, ‖F x‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ x in (0:ℝ)..1, C*x^2 := intervalIntegral.integral_mono_on zero_le_one
      (cF.norm.intervalIntegrable 0 1) (c.intervalIntegrable 0 1) h
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      norm_num
      ring

private theorem integral_linear_complex :
    (∫ x in (0:ℝ)..1, 2*(x:ℂ)) = (1:ℂ) := by
  let F (x : ℝ) := (x:ℂ)^2
  have D (x : ℝ) : HasDerivAt F (2*(x:ℂ)) x := by
    have c : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have d := c.pow 2
    change HasDerivAt F _ x at d
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using d
  have C : Continuous fun x : ℝ => 2*(x:ℂ) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x)
    (C.intervalIntegrable (0:ℝ) 1)
  simpa [F] using H

theorem norm_betaQuadraticFactor_sub_one {g : ℝ} (hg : 0 ≤ g) (w : ℂ) :
    ‖betaQuadraticFactor g w-1‖ ≤
      2*(g+stationarySkew g)*‖w‖*Real.exp (g*‖w‖)/3 := by
  let b := stationarySkew g
  have bp : 0 ≤ b := (stationarySkew_bounds hg).1
  let F (x : ℝ) := 2*betaQuadraticKernel g w x-2*(x:ℂ)
  have F₀ : betaQuadraticFactor g w-1 = ∫ x in (0:ℝ)..1, F x := by
    have c₁ : Continuous (fun x => 2*betaQuadraticKernel g w x) := by unfold betaQuadraticKernel; fun_prop
    have c₂ : Continuous (fun x : ℝ => 2*(x:ℂ)) := by fun_prop
    unfold F
    rw [intervalIntegral.integral_sub (c₁.intervalIntegrable _ _) (c₂.intervalIntegrable _ _),
      integral_linear_complex,intervalIntegral.integral_const_mul,betaQuadraticFactor]
  have cF : Continuous F := by unfold F betaQuadraticKernel; fun_prop
  rw [F₀]
  apply norm_integral_on_unit cF
  intro x hx
  let z := (g:ℂ)*w*(x:ℂ)
  let s := (b:ℂ)*w*(x:ℂ)
  let H := Real.exp (g*‖w‖)
  have zB : ‖z‖ = g*‖w‖*x := by
    simp only [z,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hg,abs_of_nonneg hx.1]
  have sB : ‖s‖ = b*‖w‖*x := by
    simp only [s,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg bp,abs_of_nonneg hx.1]
  have eq : F x = (2*(x:ℂ))*((Complex.exp z-1)+Complex.exp z*s) := by
    unfold F betaQuadraticKernel z s b
    ring
  have zH : Real.exp ‖z‖ ≤ H := exp_argument_bound hg hx w
  have h₁ : ‖Complex.exp z-1‖ ≤ g*‖w‖*x*H := calc
    _ ≤ ‖z‖*Real.exp ‖z‖ := by
      simpa [Finset.sum_range_one] using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
    _ ≤ _ := by rw [← zB]; exact mul_le_mul_of_nonneg_left zH (norm_nonneg _)
  have h₂ : ‖Complex.exp z*s‖ ≤ H*(b*‖w‖*x) := by
    rw [norm_mul,sB]
    exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm z).trans zH)
      (mul_nonneg (mul_nonneg bp (norm_nonneg _)) hx.1)
  have Q := (norm_add_le (Complex.exp z-1) (Complex.exp z*s)).trans (add_le_add h₁ h₂)
  rw [eq,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  have h := mul_le_mul_of_nonneg_left Q (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.1)
  refine h.trans_eq ?_
  dsimp only [H,b]
  ring

noncomputable def betaQuadraticKernelSlope (g : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)^2*Complex.exp ((g:ℂ)*w*(x:ℂ))*
    (((g+stationarySkew g:ℝ):ℂ)+((g*stationarySkew g:ℝ):ℂ)*w*(x:ℂ))

private theorem betaQuadraticKernel_deriv (g : ℝ) (x : ℝ) (w : ℂ) :
    HasDerivAt (fun u => betaQuadraticKernel g u x) (betaQuadraticKernelSlope g w x) w := by
  have H := hasDerivAt_id w
  have D := ((((H.const_mul (g:ℂ)).mul_const (x:ℂ)).cexp).const_mul (x:ℂ)).mul
    (((H.const_mul (stationarySkew g:ℂ)).mul_const (x:ℂ)).const_add 1)
  change HasDerivAt (fun u => betaQuadraticKernel g u x) _ w at D
  convert D using 1
  unfold betaQuadraticKernelSlope
  simp only [id_eq,ofReal_mul,ofReal_add]
  ring

private theorem norm_kernel_slope {g x : ℝ} (hg : 0 ≤ g) (hx : x ∈ Icc (0:ℝ) 1) (w : ℂ) :
    ‖betaQuadraticKernelSlope g w x‖ ≤
      x^2*Real.exp (g*‖w‖)*(g+stationarySkew g+g*stationarySkew g*‖w‖) := by
  let b := stationarySkew g
  have bp : 0 ≤ b := (stationarySkew_bounds hg).1
  have T : ‖(((g+b:ℝ):ℂ)+((g*b:ℝ):ℂ)*w*(x:ℂ))‖ ≤ g+b+g*b*‖w‖ := calc
    _ ≤ ‖((g+b:ℝ):ℂ)‖+‖((g*b:ℝ):ℂ)*w*(x:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hg bp),
        abs_of_nonneg hg,abs_of_nonneg bp,abs_of_nonneg hx.1]
      linarith only [mul_le_of_le_one_right (show 0 ≤ g*b*‖w‖ by positivity) hx.2]
  unfold betaQuadraticKernelSlope
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  have E := (Complex.norm_exp_le_exp_norm ((g:ℂ)*w*(x:ℂ))).trans (exp_argument_bound hg hx w)
  exact mul_le_mul (mul_le_mul_of_nonneg_left E (sq_nonneg x)) T (norm_nonneg _) (by positivity)

noncomputable def betaQuadraticSlope (g : ℝ) (w : ℂ) : ℂ :=
  2*(∫ x in (0:ℝ)..1, betaQuadraticKernelSlope g w x)

theorem betaQuadraticFactor_deriv {g : ℝ} (hg : 0 ≤ g) (w : ℂ) :
    HasDerivAt (betaQuadraticFactor g) (betaQuadraticSlope g w) w := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let s := Metric.ball w 1
  let r := ‖w‖+1
  let b := stationarySkew g
  have bp : 0 ≤ b := (stationarySkew_bounds hg).1
  let M := Real.exp (g*r)*(g+b+g*b*r)
  have i (v : ℂ) : Integrable (betaQuadraticKernel g v) μ :=
    (by unfold betaQuadraticKernel; fun_prop : Continuous (betaQuadraticKernel g v)).continuousOn.integrableOn_Icc
  have c : Continuous (betaQuadraticKernelSlope g w) := by unfold betaQuadraticKernelSlope; fun_prop
  have I : Integrable (fun _ : ℝ => M) μ :=
    continuous_const.continuousOn.integrableOn_Icc
  have B : ∀ᵐ x ∂μ, ∀ v ∈ s, ‖betaQuadraticKernelSlope g v x‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc (s := Icc (0:ℝ) 1) (μ := volume)] with x hx v hv
    have U : ‖v‖ ≤ r := by
      have n : ‖v-w‖ < 1 := by simpa only [s,Metric.mem_ball,dist_eq_norm] using hv
      have h := norm_add_le (v-w) w
      rw [sub_add_cancel] at h
      dsimp [r]
      linarith
    have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left U hg)
    have h₂ : g+b+g*b*‖v‖ ≤ g+b+g*b*r := by
      linarith only [mul_le_mul_of_nonneg_left U (mul_nonneg hg bp)]
    have h₃ : x^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hx.1 hx.2 2
    have h₄ : 0 ≤ g+b+g*b*r := by dsimp [r]; positivity
    exact (norm_kernel_slope hg hx v).trans
      (mul_le_mul ((mul_le_mul h₃ h₁ (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _))
        h₂ (by dsimp only [b] at bp ⊢; positivity)
        (Real.exp_pos _).le)
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w zero_lt_one : s ∈ 𝓝 w)
    (Eventually.of_forall fun v => (i v).aestronglyMeasurable) (i w) c.aestronglyMeasurable B I
    (ae_of_all _ fun x v _ => betaQuadraticKernel_deriv g x v)).2.const_mul (2:ℂ)
  unfold betaQuadraticFactor betaQuadraticSlope
  simpa only [intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc,μ] using D

theorem norm_betaQuadraticSlope_le {g : ℝ} (hg : 0 ≤ g) (w : ℂ) :
    ‖betaQuadraticSlope g w‖ ≤
      2*Real.exp (g*‖w‖)*(g+stationarySkew g+g*stationarySkew g*‖w‖)/3 := by
  have C : Continuous (betaQuadraticKernelSlope g w) := by unfold betaQuadraticKernelSlope; fun_prop
  have h := norm_integral_on_unit C (C := Real.exp (g*‖w‖)*
    (g+stationarySkew g+g*stationarySkew g*‖w‖))
    (fun x hx => (norm_kernel_slope hg hx w).trans_eq (by ring))
  rw [betaQuadraticSlope,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  nlinarith only [h]

theorem betaQuadratic_ball_bounds {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {w : ℂ}
    (hw : ‖w‖ ≤ 1/2) :
    ‖betaQuadraticFactor g w-1‖ ≤ 507/1000 ∧ ‖betaQuadraticSlope g w‖ ≤ 114/100 := by
  have gp : 0 ≤ g := hg.1
  have b₀ := (stationarySkew_bounds hg.1).1
  have b₁ : stationarySkew g ≤ 71/200 := by linarith [(stationarySkew_bounds hg.1).2,hg.2]
  have G : g*‖w‖ ≤ 71/200 := by
    have h := mul_le_mul hg.2 hw (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 71/100)
    linarith only [h]
  have E : Real.exp (g*‖w‖) ≤ 1427/1000 := (Real.exp_le_exp.mpr G).trans (by
    have h := Real.exp_bound' (x := 71/200) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith)
  constructor
  · apply (norm_betaQuadraticFactor_sub_one hg.1 w).trans
    calc
      _ ≤ (2:ℝ)*(71/100+71/200)*(1/2)*(1427/1000)/3 := by
        gcongr
        exact hg.2
      _ ≤ _ := by norm_num
  · apply (norm_betaQuadraticSlope_le hg.1 w).trans
    calc
      _ ≤ (2:ℝ)*(1427/1000)*(71/100+71/200+(71/100)*(71/200)*(1/2))/3 := by
        gcongr <;> exact hg.2
      _ ≤ _ := by norm_num

end GLZ.WaveNodes
