module

public import GLZ.BetaSectorDensity
public import GLZ.BetaLeftModeGeometry
import Mathlib.Analysis.Real.Pi.Bounds

/-! The clock interval from zero to one stays in a uniform part of
the Beta and Gamma sectors. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex MeasureTheory GLZ.NegativeClock

private theorem rightBeta_rate_lower {a t : ℝ} (ha : 1 ≤ a) (ht : t ∈ Icc (0:ℝ) 1) :
    41/100 ≤ GLZ.NegativeClock.rate a t := by
  have ap := zero_lt_one.trans_le ha
  have k : 4*a*t/(1+a)^2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [sq_nonneg (a-1),mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4*a by positivity)]
  have h : Real.sqrt (1+4*a*t/(1+a)^2) ≤ 71/50 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [k]⟩
  unfold GLZ.NegativeClock.rate
  apply (le_div_iff₀ (by positivity)).mpr
  have m := mul_le_mul_of_nonneg_left (show 1+Real.sqrt (1+4*a*t/(1+a)^2) ≤ 121/50 by
    linarith only [h]) (show 0 ≤ 1+a by positivity)
  linarith only [m,ha]

theorem clock_one_gt_one {a : ℝ} (ha : 1 ≤ a) : 1 < clock a 1 := by
  have ap := zero_lt_one.trans_le ha
  have C : Continuous (GLZ.NegativeClock.rate a) := by unfold GLZ.NegativeClock.rate; fun_prop (disch := intro x; positivity)
  have B := intervalIntegral.integral_mono_on (μ := volume) (show (0:ℝ) ≤ 1 by norm_num)
    (continuous_const.intervalIntegrable 0 1) (C.intervalIntegrable 0 1)
    (f := fun _ => (41/100:ℝ)) (fun _ h => rightBeta_rate_lower ha h)
  have c : (41/100:ℝ) ≤ correction a 1 := by simpa [correction] using B
  have L := (log_normalizer_difference one_pos ha).1
  have e : Real.log (normalizer 1) = 2-2*Real.log 2 := by norm_num [normalizer,Real.log_exp]
  rw [e] at L
  unfold clock
  rw [mul_one]
  linarith only [L,c,log_two_lt]

theorem log_normalizer_le_one {a : ℝ} (ha : 0 < a) : Real.log (normalizer a) ≤ 1 := by
  let x : ℝ := 1+1/a
  have xp : 0 < x := by unfold x; positivity
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr xp)
  rw [Real.log_inv] at L
  have e : 1-x⁻¹ = (1+a)⁻¹ := by
    unfold x
    field_simp [ha.ne',show 1+a ≠ 0 by positivity]
    ring
  have h : (1+a)⁻¹ ≤ Real.log x := e ▸ (show 1-x⁻¹ ≤ Real.log x by linarith only [L])
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+a by positivity)
  rw [mul_inv_cancel₀ (show 1+a ≠ 0 by positivity)] at H
  unfold normalizer
  rw [Real.log_exp]
  change 2-(1+a)*Real.log x ≤ 1
  linarith only [H]

theorem rightBeta_radius_mem {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) : r ∈ Ioo (1/4:ℝ) 1 := by
  have ap := zero_lt_one.trans_le ha
  have M := (clock_strictMono ap).monotoneOn
  have r₁ : r < 1 := by
    by_contra! h
    have b := M (show (1:ℝ) ∈ Ioi 0 from one_pos) hr h
    exact not_lt_of_ge hc.2 ((clock_one_gt_one ha).trans_le b)
  have r₀ : 1/4 < r := by
    by_contra! h
    have b : Real.log r ≤ -2*Real.log 2 := by
      have e := Real.log_le_log hr h
      rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub,
        show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow] at e
      simpa only [Nat.cast_ofNat,neg_mul] using e
    have l := log_lower (show (1:ℝ) ≤ 2 by norm_num)
    have k := log_normalizer_le_one ap
    have p := (correction_bounds ap hr.le).2
    have t := hc.1
    unfold clock at t
    rw [Real.log_mul (show normalizer a ≠ 0 from (Real.exp_pos _).ne') hr.ne'] at t
    linarith only [b,l,k,p,h,t]
  exact ⟨r₀,r₁⟩

theorem rightBeta_parameter_mem {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) : betaParameter a r ∈ Icc (0:ℝ) 1 := by
  have ap := zero_lt_one.trans_le ha
  have r₁ := (rightBeta_radius_mem ha hr hc).2
  have q : 0 ≤ betaParameter a r := by unfold betaParameter; positivity
  have e : betaParameter a r^2 ≤ 1 := by
    rw [betaParameter,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg ap.le hr.le)]
    apply (div_le_one (by positivity)).mpr
    nlinarith only [sq_nonneg (a-1),mul_le_mul_of_nonneg_left r₁.le ap.le]
  exact ⟨q,(sq_le_sq₀ q zero_le_one).mp (e.trans_eq (by norm_num))⟩

noncomputable def rightBetaTimeDirection : ℂ := ((20:ℂ)-21*I)/29

theorem rightBetaTimeDirection_parts :
    rightBetaTimeDirection.re = 20/29 ∧ rightBetaTimeDirection.im = -(21/29) := by
  norm_num [rightBetaTimeDirection,div_eq_mul_inv,← ofReal_ofNat,← ofReal_inv,
    mul_re,mul_im,sub_re,sub_im,I_re,I_im]

theorem rightBetaTimeDirection_mem : rightBetaTimeDirection ∈ betaTimeSector := by
  change 0 < rightBetaTimeDirection.re ∧ |rightBetaTimeDirection.im| < (11/10)*rightBetaTimeDirection.re
  rw [rightBetaTimeDirection_parts.1,rightBetaTimeDirection_parts.2]
  norm_num

theorem norm_rightBetaTimeDirection : ‖rightBetaTimeDirection‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply,rightBetaTimeDirection_parts.1,rightBetaTimeDirection_parts.2]
  norm_num

theorem betaClockNorm_right_le {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) : betaClockNorm (-h) ≤ 33/10 := by
  apply (sq_le_sq₀ (betaClockNorm_pos _).le (by norm_num)).mp
  rw [betaClockNorm_sq,neg_sq]
  have q : h^2 ≤ 1 := (pow_le_pow_left₀ hh.1 hh.2 2).trans_eq (by norm_num)
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
  nlinarith only [q,p]

theorem rightBeta_ray_binet {h t B : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hB : 0 < B) :
    let ζ := (B:ℂ)*leftBetaRay (-h) t
    0 < ζ.im ∧ -(42/100)*‖ζ‖ ≤ ζ.re := by
  let ρ := betaClockNorm (-h)
  have p : 0 < ρ := betaClockNorm_pos _
  have v := (leftBetaRay_parts (-h) t).2
  have u := (leftBetaRay_parts (-h) t).1
  change 0 < ((B:ℂ)*leftBetaRay (-h) t).im ∧ _ ≤ ((B:ℂ)*leftBetaRay (-h) t).re
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_zero,u,v,norm_mul,norm_real,
    Real.norm_of_nonneg hB.le,norm_leftBetaRay ht.le]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc]
  apply (le_div_iff₀ p).mpr
  have three : 3 ≤ ρ := Real.pi_gt_three.le.trans (betaClockNorm_ge_pi (-h))
  have H : h ≤ (42/100)*ρ := by linarith only [hh.2,three]
  nlinarith only [mul_le_mul_of_nonneg_right H (mul_pos hB ht).le]

theorem rightBeta_ray_projection {h t B : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hB : 0 < B) :
    let ζ := (B:ℂ)*leftBetaRay (-h) t
    (46/100)*‖ζ‖ ≤ (ζ*rightBetaTimeDirection).re ∧
      ζ.arg+rightBetaTimeDirection.arg ∈ Ioc (-Real.pi) Real.pi := by
  let ρ := betaClockNorm (-h)
  let ζ := (B:ℂ)*leftBetaRay (-h) t
  have p : 0 < ρ := betaClockNorm_pos _
  have im : 0 < ζ.im := (rightBeta_ray_binet hh ht hB).1
  have n : ‖ζ‖ = B*t := by unfold ζ; rw [norm_mul,norm_real,Real.norm_of_nonneg hB.le,norm_leftBetaRay ht.le]
  constructor
  · have u := (leftBetaRay_parts (-h) t).1
    have v := (leftBetaRay_parts (-h) t).2
    have E : (ζ*rightBetaTimeDirection).re = (B*t)*((21*Real.pi-20*h)/(29*ρ)) := by
      unfold ζ
      simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_zero,u,v,
        rightBetaTimeDirection_parts.1,rightBetaTimeDirection_parts.2]
      ring
    have H : (46/100:ℝ) ≤ (21*Real.pi-20*h)/(29*ρ) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [Real.pi_gt_d2,hh.2,betaClockNorm_right_le hh]
    rw [n,E]
    simpa only [mul_comm (B*t) (46/100:ℝ)] using mul_le_mul_of_nonneg_left H (mul_pos hB ht).le
  · have z : rightBetaTimeDirection.arg ≤ 0 := by
      exact (arg_neg_iff.mpr (by rw [rightBetaTimeDirection_parts.2]; norm_num)).le
    refine ⟨?_,?_⟩
    · linarith only [rightBetaTimeDirection.neg_pi_lt_arg,arg_nonneg_iff.mpr im.le]
    · linarith only [z,ζ.arg_le_pi]

end GLZ.WaveNodes
