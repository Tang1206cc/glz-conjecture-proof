module

public import GLZ.BetaScaledInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! The first two Taylor coefficients of the scaled quadratic factor
come from the corresponding elementary moments on the unit interval. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Metric Filter
open scoped Topology

private noncomputable def scaledKernel (γ : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  (s:ℂ)*betaScaledSlope γ ((s:ℂ)*w)

private noncomputable def scaledKernelSlope (γ : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  (s:ℂ)^2*(((1-(s:ℂ)*w)⁻¹)^2-(γ:ℂ)^3*((1+(γ:ℂ)*((s:ℂ)*w))⁻¹)^2)

private noncomputable def scaledKernelAcceleration (γ : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  2*(s:ℂ)^3*(((1-(s:ℂ)*w)⁻¹)^3+(γ:ℂ)^4*((1+(γ:ℂ)*((s:ℂ)*w))⁻¹)^3)

private theorem scaled_denominators {γ s : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 3/4) :
    1-(s:ℂ)*w ≠ 0 ∧ 1+(γ:ℂ)*((s:ℂ)*w) ≠ 0 := by
  have H : ‖(s:ℂ)*w‖ ≤ 3/4 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hw
  have J : ‖(γ:ℂ)*((s:ℂ)*w)‖ ≤ 3/4 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans H
  constructor
  · intro e
    rw [← sub_eq_zero.mp e,norm_one] at H
    norm_num at H
  · intro e
    have z : (γ:ℂ)*((s:ℂ)*w) = -1 := by linear_combination e
    rw [z,norm_neg,norm_one] at J
    norm_num at J

private theorem scaledKernel_deriv {γ s : ℝ} {w : ℂ}
    (a : 1-(s:ℂ)*w ≠ 0) (b : 1+(γ:ℂ)*((s:ℂ)*w) ≠ 0) :
    HasDerivAt (fun w => scaledKernel γ w s) (scaledKernelSlope γ w s) w := by
  have x := (((hasDerivAt_id w).const_mul (s:ℂ)).const_sub 1).inv a
  have y := ((((hasDerivAt_id w).const_mul (s:ℂ)).const_mul (γ:ℂ)).const_add 1).inv b
  have d := (x.add (y.const_mul ((γ:ℂ)^2))).const_mul (s:ℂ)
  convert d using 1
  · funext v
    simp only [scaledKernel,betaScaledSlope,Pi.add_apply,Pi.inv_apply,id_eq,div_eq_mul_inv]
  · simp only [scaledKernelSlope,id_eq,mul_one,neg_neg,div_eq_mul_inv,inv_pow,neg_mul,neg_sub]
    ring

private theorem scaledKernelSlope_deriv {γ s : ℝ} {w : ℂ}
    (a : 1-(s:ℂ)*w ≠ 0) (b : 1+(γ:ℂ)*((s:ℂ)*w) ≠ 0) :
    HasDerivAt (fun w => scaledKernelSlope γ w s) (scaledKernelAcceleration γ w s) w := by
  have x := ((((hasDerivAt_id w).const_mul (s:ℂ)).const_sub 1).inv a).pow 2
  have y := (((((hasDerivAt_id w).const_mul (s:ℂ)).const_mul (γ:ℂ)).const_add 1).inv b).pow 2
  have d := (x.sub (y.const_mul ((γ:ℂ)^3))).const_mul ((s:ℂ)^2)
  convert d using 1
  · funext v
    simp only [scaledKernelSlope,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,id_eq]
  · simp only [scaledKernelAcceleration,Pi.inv_apply,id_eq,mul_one,show (2-1:ℕ) = 1 by decide,
      pow_one,Nat.cast_ofNat,div_eq_mul_inv,← inv_pow,neg_neg,neg_mul]
    ring

private theorem scaledUnitIntegral_hasDerivAt {F G : ℂ → ℝ → ℂ}
    (f : ContinuousOn (Function.uncurry F) (closedBall (0:ℂ) (3/4) ×ˢ Icc (0:ℝ) 1))
    (g : ContinuousOn (Function.uncurry G) (closedBall (0:ℂ) (3/4) ×ˢ Icc (0:ℝ) 1))
    (d : ∀ s ∈ Icc (0:ℝ) 1, ∀ w ∈ ball (0:ℂ) (3/4), HasDerivAt (fun w => F w s) (G w s) w)
    {w : ℂ} (hw : ‖w‖ < 3/4) :
    HasDerivAt (fun v => ∫ s in Icc (0:ℝ) 1, F v s) (∫ s in Icc (0:ℝ) 1, G w s) w := by
  let S := ball (0:ℂ) (3/4)
  let T := Icc (0:ℝ) 1
  let μ := volume.restrict T
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) (3/4)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn g
  have h : w ∈ S := by simpa only [S,mem_ball,dist_zero_right] using hw
  have M : S ∈ 𝓝 w := isOpen_ball.mem_nhds h
  have M' : ∀ᶠ v in 𝓝 w, v ∈ S := M
  have c {v : ℂ} (hv : v ∈ S) : ContinuousOn (F v) T :=
    f.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨ball_subset_closedBall hv,hs⟩)
  have e : ContinuousOn (G w) T := g.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hs => ⟨ball_subset_closedBall h,hs⟩)
  have B : ∀ᵐ s ∂μ, ∀ v ∈ S, ‖G v s‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := T) measurableSet_Icc] with s hs v hv
    exact hC (v,s) ⟨ball_subset_closedBall hv,hs⟩
  change HasDerivAt (fun v => ∫ s, F v s ∂μ) (∫ s, G w s ∂μ) w
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le M
    (M'.mono fun v hv => (c hv).aestronglyMeasurable measurableSet_Icc)
    (c h).integrableOn_Icc (e.aestronglyMeasurable measurableSet_Icc) B
    continuous_const.continuousOn.integrableOn_Icc ?_).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := T) measurableSet_Icc] with s hs v hv
  exact d s hs v hv

private theorem scaledKernel_continuous {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    let T := closedBall (0:ℂ) (3/4) ×ˢ Icc (0:ℝ) 1
    ContinuousOn (Function.uncurry (scaledKernel γ)) T ∧
      ContinuousOn (Function.uncurry (scaledKernelSlope γ)) T ∧
      ContinuousOn (Function.uncurry (scaledKernelAcceleration γ)) T := by
  dsimp only
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := scaled_denominators hγ hx.2 (by simpa only [mem_closedBall,dist_zero_right] using hx.1)
    unfold Function.uncurry scaledKernel betaScaledSlope
    fun_prop (disch := assumption)
  constructor
  · intro x hx
    obtain ⟨a,b⟩ := scaled_denominators hγ hx.2 (by simpa only [mem_closedBall,dist_zero_right] using hx.1)
    unfold Function.uncurry scaledKernelSlope
    fun_prop (disch := assumption)
  · intro x hx
    obtain ⟨a,b⟩ := scaled_denominators hγ hx.2 (by simpa only [mem_closedBall,dist_zero_right] using hx.1)
    unfold Function.uncurry scaledKernelAcceleration
    fun_prop (disch := assumption)

private theorem scaledUnitIntegral_pow (n : ℕ) :
    (∫ s in Icc (0:ℝ) 1, (s:ℂ)^n) = (1:ℂ)/(n+1) := by
  simp_rw [← ofReal_pow]
  rw [integral_complex_ofReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,ofReal_div,ofReal_one,ofReal_add,ofReal_natCast]

theorem betaScaledQuadratic_jets {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) :
    deriv (betaScaledQuadratic γ) 0 = (1-(γ:ℂ)^3)/3 ∧
      deriv (deriv (betaScaledQuadratic γ)) 0 = (1+(γ:ℂ)^4)/2 := by
  let F := betaScaledQuadratic γ
  let P (v : ℂ) := ∫ s in Icc (0:ℝ) 1, scaledKernelSlope γ v s
  let Q (v : ℂ) := ∫ s in Icc (0:ℝ) 1, scaledKernelAcceleration γ v s
  have H := scaledKernel_continuous hγ
  have d₁ {w : ℂ} (hw : ‖w‖ < 3/4) : HasDerivAt F (P w) w :=
    scaledUnitIntegral_hasDerivAt H.1 H.2.1 (fun s hs v hv => by
      obtain ⟨a,b⟩ := scaled_denominators hγ hs (ball_subset_closedBall hv |> fun h => by
        simpa only [mem_closedBall,dist_zero_right] using h)
      exact scaledKernel_deriv a b) hw
  have d₂ : HasDerivAt P (Q 0) 0 :=
    scaledUnitIntegral_hasDerivAt H.2.1 H.2.2 (fun s hs v hv => by
      obtain ⟨a,b⟩ := scaled_denominators hγ hs (ball_subset_closedBall hv |> fun h => by
        simpa only [mem_closedBall,dist_zero_right] using h)
      exact scaledKernelSlope_deriv a b) (by norm_num)
  have e : deriv F =ᶠ[𝓝 (0:ℂ)] P := by
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 3/4)] with w hw
    exact (d₁ (by simpa only [mem_ball,dist_zero_right] using hw)).deriv
  change deriv F 0 = _ ∧ deriv (deriv F) 0 = _
  rw [e.self_of_nhds,e.deriv_eq,d₂.deriv]
  unfold P Q scaledKernelSlope scaledKernelAcceleration
  simp only [mul_zero,sub_zero,add_zero,inv_one,one_pow,mul_one]
  constructor
  · rw [integral_mul_const,scaledUnitIntegral_pow]
    norm_num
    ring
  · simp_rw [mul_assoc (2:ℂ)]
    rw [integral_const_mul,integral_mul_const,scaledUnitIntegral_pow]
    norm_num
    ring

end GLZ.WaveNodes
