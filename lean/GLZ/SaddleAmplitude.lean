module

public import GLZ.BinetRationalScale
public import GLZ.SaddleReflectionFactor
public import GLZ.SaddleRadialBounds

/-! The same pointwise amplitude bounds apply to both saddle regimes.
At small ray angles the reflection factor retains the cancellation. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set GLZ.Binet

noncomputable def saddleAmplitudeLog (a g θ gap x : ℝ) : ℂ :=
  angularScaleLog a g (Real.pi/2-θ) (Real.exp x)+
    if θ ≤ Real.pi/4 then saddleReflectionLog θ gap x else 0

noncomputable def saddleAmplitude (a g θ gap q : ℝ) : ℂ :=
  Complex.exp (saddleAmplitudeLog a g θ gap (Real.log q))

private theorem complementary_ray {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    Real.pi/2-θ ∈ Ioo (0:ℝ) (Real.pi/2) :=
  ⟨sub_pos.mpr hθ.2,by linarith only [hθ.1]⟩

theorem saddleAmplitude_eq {a g θ gap q : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) (gap₀ : 0 < gap) (hq : 0 < q) :
    saddleAmplitude a g θ gap q = scaleStirling a g (angularBinetPoint q (Real.pi/2-θ))*
      (if θ ≤ Real.pi/4 then saddleReflectionFactor θ (gap*q) else 1) := by
  unfold saddleAmplitude saddleAmplitudeLog
  rw [Complex.exp_add,Real.exp_log hq,← scaleStirling_angular_eq ha hg hq (complementary_ray hθ)]
  by_cases h : θ ≤ Real.pi/4
  · simp only [if_pos h]
    rw [saddleReflectionLog,Real.exp_log hq,Complex.exp_log]
    have s := saddleReflection_positive (show θ ∈ Ico (0:ℝ) (Real.pi/2) from ⟨hθ.1.le,hθ.2⟩)
      (mul_pos gap₀ hq)
    exact fun e => s.ne' (by rw [e,zero_re])
  · simp only [if_neg h,Complex.exp_zero]

private theorem saddleAmplitudeLog_im_le {a g θ gap : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) (gap₀ : 0 < gap) (x : ℝ) :
    |(saddleAmplitudeLog a g θ gap x).im| ≤ 3*Real.pi/8 := by
  have h := angularScaleLog_im_bound ha hg (Real.exp_pos x) (complementary_ray hθ)
  unfold saddleAmplitudeLog
  by_cases p : θ ≤ Real.pi/4
  · rw [if_pos p,add_im]
    have t := saddleReflection_arg_le
      (show θ ∈ Ico (0:ℝ) (Real.pi/2) from ⟨hθ.1.le,hθ.2⟩) (mul_pos gap₀ (Real.exp_pos x))
    rw [saddleReflectionLog,Complex.log_im]
    exact (abs_add_le _ _).trans ((add_le_add h t).trans (by linarith only [p]))
  · rw [if_neg p,add_zero]
    exact h.trans (by linarith only [hθ.1,Real.pi_pos])

private theorem saddleAmplitudeLog_lipschitz {a g θ gap : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) (gap₀ : 0 < gap) (x y : ℝ) :
    ‖saddleAmplitudeLog a g θ gap x-saddleAmplitudeLog a g θ gap y‖ ≤ 3*|x-y| := by
  have h := angularScaleLog_logRadius_lipschitz ha hg (complementary_ray hθ) x y
  unfold saddleAmplitudeLog
  by_cases p : θ ≤ Real.pi/4
  · simp only [if_pos p,add_sub_add_comm]
    have t := saddleReflectionLog_lipschitz ⟨hθ.1.le,p⟩ gap₀ x y
    linarith only [norm_add_le
      (angularScaleLog a g (Real.pi/2-θ) (Real.exp x)-angularScaleLog a g (Real.pi/2-θ) (Real.exp y))
      (saddleReflectionLog θ gap x-saddleReflectionLog θ gap y),h,t]
  · simp only [if_neg p,add_zero]
    linarith only [h,abs_nonneg (x-y)]

theorem saddleAmplitude_nonzero (a g θ gap q : ℝ) : saddleAmplitude a g θ gap q ≠ 0 :=
  Complex.exp_ne_zero _

theorem saddleAmplitude_projection {a g θ gap : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) (gap₀ : 0 < gap) (q : ℝ) :
    (3/8)*‖saddleAmplitude a g θ gap q‖ ≤ (saddleAmplitude a g θ gap q).re := by
  let z := saddleAmplitudeLog a g θ gap (Real.log q)
  have B := saddleAmplitudeLog_im_le ha hg hθ gap₀ (Real.log q)
  have p : Real.cos (3*Real.pi/8) ≤ Real.cos z.im := by
    rw [← Real.cos_abs z.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) B
  change (3/8)*‖Complex.exp z‖ ≤ (Complex.exp z).re
  rw [Complex.norm_exp,Complex.exp_re,mul_comm (3/8:ℝ)]
  exact mul_le_mul_of_nonneg_left (positiveSaddleCosine.trans p) (Real.exp_pos _).le

theorem saddleAmplitude_scale {a g θ gap q t : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) (gap₀ : 0 < gap) (hq : 0 < q) (ht : 0 ≤ t) :
    let f := saddleAmplitude a g θ gap
    ‖f (q/(1+t))‖ ≤ ‖f q‖*(1+t)^3 ∧
      (3/8)*(‖f q‖/(1+t)^3) ≤ (f (q/(1+t))).re := by
  let x := 1+t
  let f := saddleAmplitude a g θ gap
  let z := saddleAmplitudeLog a g θ gap (Real.log (q/x))
  let w := saddleAmplitudeLog a g θ gap (Real.log q)
  have xp : 0 < x := by unfold x; positivity
  have l : 0 ≤ Real.log x := Real.log_nonneg (by unfold x; linarith only [ht])
  have S := (abs_re_le_norm (z-w)).trans
    (saddleAmplitudeLog_lipschitz ha hg hθ gap₀ (Real.log (q/x)) (Real.log q))
  have d : Real.log (q/x)-Real.log q = -Real.log x := by
    rw [Real.log_div hq.ne' xp.ne']
    ring
  rw [sub_re,d,abs_neg,abs_of_nonneg l] at S
  have e : Real.exp (3*Real.log x) = x^3 := by
    have e : Real.log (x^(3:ℕ)) = 3*Real.log x := by
      simpa only [Nat.cast_ofNat] using Real.log_pow x 3
    rw [← e,Real.exp_log (pow_pos xp _)]
  have A : ‖f (q/x)‖ ≤ ‖f q‖*x^3 := by
    change ‖Complex.exp z‖ ≤ ‖Complex.exp w‖*x^3
    rw [Complex.norm_exp,Complex.norm_exp,← e,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp S).2])
  have B : ‖f q‖/x^3 ≤ ‖f (q/x)‖ := by
    change ‖Complex.exp w‖/x^3 ≤ ‖Complex.exp z‖
    apply (div_le_iff₀ (pow_pos xp _)).mpr
    rw [Complex.norm_exp,Complex.norm_exp,← e,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp S).1])
  exact ⟨A,(mul_le_mul_of_nonneg_left B (by norm_num)).trans
    (saddleAmplitude_projection ha hg hθ gap₀ (q/x))⟩

end GLZ.PositivePhase
