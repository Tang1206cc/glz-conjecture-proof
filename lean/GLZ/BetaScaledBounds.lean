module

public import GLZ.BetaScaledTime
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bounds on the scaled quadratic factor that are uniform throughout
the Beta parameter interval and on the disk used for complex inversion. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory

private theorem inv_one_plus_norm_le_re_inv_one_sub {u : ℂ} (hu : ‖u‖ < 1) :
    (1+‖u‖)⁻¹ ≤ ((1-u)⁻¹).re := by
  have p : 0 < 1+‖u‖ := by positivity
  have q : 1-u ≠ 0 := by
    intro e
    have h := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one] at h
    linarith only [h,hu]
  have e : normSq (1-u) = 1-2*u.re+‖u‖^2 := by
    rw [Complex.sq_norm,normSq_apply,normSq_apply,sub_re,sub_im,one_re,one_im]
    ring
  rw [← one_div,inv_re,sub_re,one_re]
  apply (div_le_div_iff₀ p (normSq_pos.mpr q)).mpr
  have H := mul_nonneg (sub_nonneg.mpr hu.le)
    (by linarith only [neg_le_of_abs_le (abs_re_le_norm u)] : 0 ≤ ‖u‖+u.re)
  nlinarith only [e,H]

private theorem scaledSlope_lower {γ R : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ R) (hR : R < 1) :
    (1+γ^2)/(1+R) ≤ (betaScaledSlope γ u).re := by
  have R₀ : 0 ≤ R := (norm_nonneg _).trans hu
  have q : ‖-((γ:ℂ)*u)‖ ≤ R := by
    rw [norm_neg,norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans hu
  have H (v : ℂ) (hv : ‖v‖ ≤ R) : (1+R)⁻¹ ≤ ((1-v)⁻¹).re :=
    (inv_anti₀ (by positivity) (show 1+‖v‖ ≤ 1+R by gcongr)).trans
      (inv_one_plus_norm_le_re_inv_one_sub (hv.trans_lt hR))
  have J := H _ q
  rw [sub_neg_eq_add] at J
  have B := mul_le_mul_of_nonneg_left J (sq_nonneg γ)
  simp only [betaScaledSlope,div_eq_mul_inv,← ofReal_pow,add_re,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,add_mul,one_mul]
  exact add_le_add (H _ hu) B

theorem betaScaledSlope_lower {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) :
    (8/7)*betaScaledLeading γ ≤ (betaScaledSlope γ u).re := by
  apply (le_of_eq ?_).trans (scaledSlope_lower hγ hu (by norm_num))
  unfold betaScaledLeading
  ring

private theorem scaledKernel_integrable {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 3/4) :
    IntegrableOn (fun s : ℝ => (s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)) (Icc 0 1) := by
  apply ContinuousOn.integrableOn_Icc
  intro s hs
  have he : ‖(s:ℂ)*u‖ ≤ (3/4:ℝ) := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hu
  have hn : ‖(γ:ℂ)*((s:ℂ)*u)‖ ≤ (3/4:ℝ) := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans he
  have A : 1-(s:ℂ)*u ≠ 0 := by
    intro e
    have h := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one] at h
    linarith only [he,h]
  have B : 1+(γ:ℂ)*((s:ℂ)*u) ≠ 0 := by
    intro e
    have z : (γ:ℂ)*((s:ℂ)*u) = -(1:ℂ) := by linear_combination e
    have h := congrArg norm z
    rw [norm_neg,norm_one] at h
    linarith only [hn,h]
  unfold betaScaledSlope
  fun_prop (disch := assumption)

theorem betaScaledQuadratic_lower {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ ≤ 3/4) :
    (13/20)*betaScaledLeading γ ≤ (betaScaledQuadratic γ u).re := by
  let K (s : ℝ) := (s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)
  let H (s : ℝ) := (1+γ^2)*(s-(3/4)*s^2+(9/28)*s^3)
  have ki := scaledKernel_integrable hγ hu
  have hi : IntegrableOn H (Icc 0 1) :=
    (by unfold H; fun_prop : Continuous H).continuousOn.integrableOn_Icc
  have E : (∫ s in Icc (0:ℝ) 1, H s) = (1+γ^2)*(37/112) := by
    have c : ∀ n : ℕ, IntervalIntegrable (fun x : ℝ => x^n) volume 0 1 :=
      fun n => (by fun_prop : Continuous (fun x : ℝ => x^n)).intervalIntegrable 0 1
    have c₁ : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable 0 1
    have e₂ := (c 2).const_mul (3/4:ℝ)
    have e₃ := (c 3).const_mul (9/28:ℝ)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    unfold H
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (c₁.sub e₂) e₃,
      intervalIntegral.integral_sub c₁ e₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rw [show (∫ x in (0:ℝ)..1, x) = 1/2 by simpa using
      (show (∫ x in (0:ℝ)..1, x^1) = 1/2 by rw [integral_pow]; norm_num)]
    norm_num [integral_pow]
  have J : (∫ s in Icc (0:ℝ) 1, H s) ≤ ∫ s in Icc (0:ℝ) 1, (K s).re := by
    apply setIntegral_mono_on hi ki.re measurableSet_Icc
    intro s hs
    let r := (3/4)*s
    have r₀ : 0 ≤ r := mul_nonneg (by norm_num) hs.1
    have r₁ : r ≤ 3/4 := by unfold r; linarith only [hs.2]
    have u₀ : ‖(s:ℂ)*u‖ ≤ r := by
      rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_left hu hs.1).trans_eq (mul_comm _ _)
    have q := scaledSlope_lower hγ u₀ (r₁.trans_lt (by norm_num))
    have b : 1-r+r^2/(7/4) ≤ (1+r)⁻¹ := calc
      _ ≤ 1-r+r^2/(1+r) := add_le_add_right
        (div_le_div_of_nonneg_left (sq_nonneg r) (show 0 < 1+r by positivity)
          (show 1+r ≤ (7/4:ℝ) by linarith only [r₁])) _
      _ = _ := by field_simp [(show 0 < 1+r by positivity).ne'] <;> ring
    change H s ≤ ((s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)).re
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    have cq : (1+γ^2)*(1-r+r^2/(7/4)) ≤ (betaScaledSlope γ ((s:ℂ)*u)).re := by
      exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (by
        simpa only [div_eq_mul_inv] using q)
    exact (le_of_eq (by unfold H r; ring)).trans (mul_le_mul_of_nonneg_left cq hs.1)
  rw [E] at J
  change _ ≤ ∫ s in Icc (0:ℝ) 1, RCLike.re ((s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)) at J
  rw [integral_re ki] at J
  apply le_trans _ J
  unfold betaScaledLeading
  nlinarith only [sq_nonneg γ]

private theorem weighted_reciprocal_integral :
    (∫ s in Icc (0:ℝ) 1, s/(1-(3/4)*s)) < 23/20 := by
  let ρ : ℝ := 3/4
  let F (s : ℝ) := (-Real.log (1-ρ*s)-ρ*s)/ρ^2
  have p (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1-ρ*s := by
    unfold ρ
    linarith only [hs.2]
  have D (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F (s/(1-ρ*s)) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have A := ((hasDerivAt_id s).const_mul ρ).const_sub 1
    have B := (hasDerivAt_id s).const_mul ρ
    have G := ((((Real.hasDerivAt_log (p s hs).ne').comp s A).neg).sub B).div_const (ρ^2)
    change HasDerivAt F _ s at G
    convert G using 1
    simp only [id_eq,mul_one]
    have h := (p s hs).ne'
    rw [show s/(1-ρ*s) = ρ*s/(ρ*(1-ρ*s)) by
      field_simp [h,show ρ ≠ 0 by norm_num [ρ]]]
    rw [← one_div]
    field_simp [h,show ρ ≠ 0 by norm_num [ρ]] <;> ring
  have C : ContinuousOn (fun s : ℝ => s/(1-ρ*s)) (Icc 0 1) :=
    continuousOn_id.div (by fun_prop) (fun s hs => (p s hs).ne')
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt D
    (C.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have e : F 1-F 0 = (Real.log 4-3/4)/(3/4)^2 := by
    have invLog : -Real.log (1/4) = Real.log 4 := by rw [one_div,Real.log_inv,neg_neg]
    norm_num [F,ρ,invLog]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,← show
    (fun s : ℝ => s/(1-ρ*s)) = (fun s : ℝ => s/(1-(3/4)*s)) from rfl,H,e]
  have z : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h : Real.log 4 < (2:ℝ)*(693148/1000000) := by
    rw [z]
    exact mul_lt_mul_of_pos_left (Real.log_two_lt_d9.trans (by norm_num)) (by norm_num)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < (3/4)^2)]
  linarith only [h]

theorem norm_betaScaledQuadratic_le {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1)
    {u : ℂ} (hu : ‖u‖ ≤ 3/4) :
    ‖betaScaledQuadratic γ u‖ ≤ (23/10)*betaScaledLeading γ := by
  let K (s : ℝ) := (s:ℂ)*betaScaledSlope γ ((s:ℂ)*u)
  let H (s : ℝ) := s/(1-(3/4)*s)
  have p (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1-(3/4)*s := by linarith only [hs.2]
  have hi : IntegrableOn H (Icc 0 1) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.div (by fun_prop) (fun s hs => (p s hs).ne')
  have I := hi.const_mul (1+γ^2)
  have B : ‖betaScaledQuadratic γ u‖ ≤ (1+γ^2)*(∫ s in Icc (0:ℝ) 1, H s) := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le I
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) 1) measurableSet_Icc] with s hs
    let z := (s:ℂ)*u
    have zU : ‖z‖ ≤ (3/4)*s := by
      unfold z
      rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1,mul_comm s]
      exact mul_le_mul_of_nonneg_right hu hs.1
    have gU : ‖(γ:ℂ)*z‖ ≤ (3/4)*s := by
      rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans zU
    have v : 1-(3/4)*s ≤ ‖1-z‖ := by
      have e := norm_sub_norm_le (1:ℂ) z
      rw [norm_one] at e
      linarith only [e,zU]
    have w : 1-(3/4)*s ≤ ‖1+(γ:ℂ)*z‖ := by
      have e := norm_sub_norm_le (1:ℂ) (-((γ:ℂ)*z))
      rw [norm_one,norm_neg,sub_neg_eq_add] at e
      linarith only [e,gU]
    have slope : ‖betaScaledSlope γ z‖ ≤ (1+γ^2)/(1-(3/4)*s) := by
      unfold betaScaledSlope
      apply (norm_add_le _ _).trans
      rw [norm_inv,norm_div,norm_pow,norm_real,Real.norm_of_nonneg hγ.1,add_div]
      exact add_le_add (by simpa only [one_div] using inv_anti₀ (p s hs) v)
        (div_le_div_of_nonneg_left (sq_nonneg γ) (p s hs) w)
    change ‖K s‖ ≤ (1+γ^2)*H s
    unfold K H
    rw [norm_mul,norm_real,Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_left slope hs.1).trans_eq (by ring)
  exact B.trans ((mul_le_mul_of_nonneg_left (show (∫ s in Icc (0:ℝ) 1, H s) ≤ 23/20
      from weighted_reciprocal_integral.le) (by positivity)).trans_eq (by unfold betaScaledLeading; ring))

end GLZ.WaveNodes
