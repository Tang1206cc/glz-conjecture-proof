module

public import GLZ.BetaRotatedModes
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The centered Fourier amplitude can be evaluated on the imaginary
axis using exact Gamma ratios. The Beta factor is holomorphic across
that axis by the integrable Euler majorant. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex MeasureTheory Set Metric GLZ.Binet GLZ.NegativeClock

private theorem norm_cosh_le_exp_norm (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.cosh,norm_div,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have a := Complex.norm_exp_le_exp_norm z
  have b := Complex.norm_exp_le_exp_norm (-z)
  rw [norm_neg] at b
  have p := norm_add_le (Complex.exp z) (Complex.exp (-z))
  linarith only [a,b,p]

private theorem betaDensity_quarter_integrable :
    IntegrableOn (betaDensity (1/4)) (Ioo (0:ℝ) 1) :=
  (betaIntegral_convergent (u := 1/2) (v := 1/4)
    (by norm_num : 0 < (1/2:ℂ).re) (by norm_num : 0 < (1/4:ℂ).re)).1.mono_set Ioo_subset_Ioc_self

private theorem norm_betaDensity_atLeast_quarter {u : ℂ} (hu : -(1/4:ℝ) ≤ u.re)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ‖betaDensity (u+1/2) x‖ ≤ ‖betaDensity (1/4) x‖ := by
  unfold betaDensity
  rw [norm_mul,norm_mul,← ofReal_one,← ofReal_sub,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2),
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have q : (1/4-1:ℂ).re ≤ (u+1/2-1:ℂ).re := by
    simp only [sub_re,add_re,one_re,show (1/4:ℂ).re = 1/4 by norm_num,
      show (1/2:ℂ).re = 1/2 by norm_num]
    linarith only [hu]
  exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hx.2) (by linarith only [hx.1]) q

theorem betaTransform_differentiableAt_strip (g : ℝ) {u : ℂ} (hu : -(1/4:ℝ) < u.re) :
    DifferentiableAt ℂ (betaTransform g) u := by
  let d := (u.re+1/4)/4
  let C := Real.exp (|g| * (‖u‖+2*d))
  let F (w : ℂ) (t : ℝ) := Complex.cosh ((g:ℂ)*w*(Real.sqrt t:ℂ))*betaDensity (w+1/2) t
  let B (t : ℝ) := C*‖betaDensity (1/4) t‖
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have dp : 0 < d := by unfold d; linarith only [hu]
  have M (w : ℂ) : Measurable (F w) := by unfold F betaDensity; fun_prop
  have I : Integrable B μ := betaDensity_quarter_integrable.norm.const_mul C
  have T (w : ℂ) (hw : w ∈ ball u (2*d)) : -(1/4:ℝ) ≤ w.re ∧ ‖w‖ ≤ ‖u‖+2*d := by
    have h := mem_ball.mp hw
    rw [dist_eq_norm] at h
    have R := (abs_le.mp ((abs_re_le_norm (w-u)).trans h.le)).1
    rw [sub_re] at R
    have H := norm_add_le (w-u) u
    rw [sub_add_cancel] at H
    refine ⟨?_,by linarith only [h,H]⟩
    unfold d at R
    linarith only [R,hu]
  unfold betaTransform
  change DifferentiableAt ℂ (fun w => ∫ t, F w t ∂μ) u
  apply differentiableAt_integral_of_dominated_holomorphic dp (fun w _ => (M w).aestronglyMeasurable) _ _ I
  · filter_upwards [ae_restrict_mem (s := Ioo (0:ℝ) 1) (μ := volume) measurableSet_Ioo] with t ht
    have ne : (1-(t:ℂ)) ≠ 0 := by
      rw [← ofReal_one,← ofReal_sub]
      exact ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
    intro w _
    apply DifferentiableAt.differentiableWithinAt
    unfold F betaDensity
    simp only [cpow_def_of_ne_zero ne]
    fun_prop
  · filter_upwards [ae_restrict_mem (s := Ioo (0:ℝ) 1) (μ := volume) measurableSet_Ioo] with t ht w hw
    have s₀ : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht.2.le
    have H : ‖(g:ℂ)*w*(Real.sqrt t:ℂ)‖ ≤ |g| * (‖u‖+2*d) := by
      rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (norm_nonneg _)) s₀).trans
        (mul_le_mul_of_nonneg_left (T w hw).2 (abs_nonneg _))
    unfold F B C
    rw [norm_mul]
    exact mul_le_mul ((norm_cosh_le_exp_norm _).trans (Real.exp_le_exp.mpr H))
      (norm_betaDensity_atLeast_quarter (T w hw).1 ht) (norm_nonneg _) (Real.exp_pos _).le

noncomputable def closedCenteredCoeff (b r : ℝ) (s : ℂ) : ℂ :=
  scaleStirling b 1 s*scaleStirling 1 2 (((b:ℂ)+1)*s)*
    centeredBeta (betaParameter b r) (((b:ℂ)+1)*s)

theorem closedCenteredCoeff_eq {b r : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    closedCenteredCoeff b r s = centeredCoeff b r s := by
  have p : 0 < (((b:ℂ)+1)*s).re := by
    simpa only [← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_pos (show 0 < b+1 by positivity) hs
  unfold closedCenteredCoeff centeredCoeff betaGammaLog
  rw [scaleStirling_eq_exp_moments hb one_pos hs,
    scaleStirling_eq_exp_moments one_pos (by norm_num : (0:ℝ) < 2) p,← Complex.exp_add]
  simp only [ofReal_one,ofReal_ofNat,one_mul]
  congr 2
  ring

theorem closedCenteredCoeff_differentiableAt {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (hn : s ≠ 0) : DifferentiableAt ℂ (closedCenteredCoeff b r) s := by
  let K := (b:ℂ)+1
  have kp : 0 < b+1 := by positivity
  have p : 0 ≤ (K*s).re := by
    simpa only [K,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_nonneg kp.le hs
  have n : K*s ≠ 0 := mul_ne_zero (by
    unfold K
    rw [← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr kp.ne') hn
  have d : DifferentiableAt ℂ (fun w : ℂ => K*w) s := by fun_prop
  have a := differentiableAt_scaleStirling hb one_pos hs hn
  have b' := (differentiableAt_scaleStirling one_pos (by norm_num : (0:ℝ) < 2) p n).comp s d
  have c := (betaTransform_differentiableAt_strip (betaParameter b r)
    ((by norm_num : -(1/4:ℝ) < 0).trans_le p))
  have e : DifferentiableAt ℂ (centeredBeta (betaParameter b r)) (K*s) := by
    unfold centeredBeta
    exact (by fun_prop : DifferentiableAt ℂ (fun u : ℂ =>
      Complex.exp (-(betaPeak (betaParameter b r):ℂ)*u)) (K*s)).mul c
  exact (a.mul b').mul (e.comp s d)

theorem norm_closedCenteredCoeff_le {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ}
    (hs : 0 ≤ s.re) (hn : s ≠ 0) :
    ‖closedCenteredCoeff b r s‖ ≤ Real.exp (betaGammaBound b)*Real.pi := by
  let K := (b:ℂ)+1
  have kp : 0 < b+1 := by positivity
  have p : 0 ≤ (K*s).re := by
    simpa only [K,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_nonneg kp.le hs
  have n : K*s ≠ 0 := mul_ne_zero (by
    unfold K
    rw [← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr kp.ne') hn
  have a := norm_scaleStirling_le hb one_pos hs hn
  have b' := norm_scaleStirling_le one_pos (by norm_num : (0:ℝ) < 2) p n
  have c := norm_centeredBeta_le (betaParameter b r) p
  unfold closedCenteredCoeff
  rw [norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul a b' (norm_nonneg _) (Real.exp_pos _).le)
    c (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  unfold betaGammaBound
  ring_nf

end GLZ.WaveNodes
