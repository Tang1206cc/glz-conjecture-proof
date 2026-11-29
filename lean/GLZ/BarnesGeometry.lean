module

public import GLZ.BarnesSaddleIntegral
public import GLZ.BetaRightGeometry
public import GLZ.BetaRadialCarrier
public import GLZ.NegativeProbePhase
import Mathlib.Analysis.Real.Pi.Bounds

/-! Real clock bounds on the half-radius window and the relation
between its reflected phase and the prescribed negative probes. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock
open scoped ComplexConjugate

private theorem rate_le_scale {a r : ℝ} (ap : 0 < a) (rp : 0 ≤ r) :
    GLZ.NegativeClock.rate a r ≤ a/(1+a) := by
  have p : 1 ≤ Real.sqrt (1+4*a*r/(1+a)^2) := Real.one_le_sqrt.mpr (by
    have e : 0 ≤ 4*a*r/(1+a)^2 := by positivity
    linarith only [e])
  unfold GLZ.NegativeClock.rate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have e := mul_le_mul_of_nonneg_left p (show 0 ≤ a*(1+a) by positivity)
  nlinarith only [e]

private theorem correction_le_scale {a r : ℝ} (a₀ : 0 < a) (r₀ : 0 ≤ r) :
    correction a r ≤ r*(a/(1+a)) := by
  have C : Continuous (GLZ.NegativeClock.rate a) := by
    unfold GLZ.NegativeClock.rate
    fun_prop (disch := intro x; positivity)
  have e := intervalIntegral.integral_mono_on (μ := volume) r₀ (C.intervalIntegrable 0 r)
    (continuous_const.intervalIntegrable 0 r) (g := fun _ => a/(1+a))
    (fun t h => rate_le_scale a₀ h.1)
  simpa [correction,mul_div_assoc] using e

theorem barnes_half_radius_a_gt {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hr₂ : r ≤ a/2) (hh : 1 ≤ clock a r) : 3/2 < a := by
  by_contra! H
  have ap := zero_lt_one.trans ha
  have h := (log_normalizer_difference ap H).1
  have p : Real.log (normalizer (3/2)) ≤ 3/4 := by
    have Q := log_lower (a := 5/3) (by norm_num)
    rw [normalizer,Real.log_exp,show (1:ℝ)+1/(3/2)=5/3 by norm_num]
    linarith only [Q]
  have s : a/(1+a) ≤ 3/5 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [H]
  have R : r ≤ 3/4 := by linarith only [hr₂,H]
  have L := Real.log_le_sub_one_of_pos hr
  have E := (correction_le_scale ap hr.le).trans (mul_le_mul R s (by positivity) (by norm_num))
  unfold clock at hh
  rw [Real.log_mul (show normalizer a ≠ 0 from (Real.exp_pos _).ne') hr.ne'] at hh
  linarith only [h,p,R,L,E,hh]

theorem barnes_half_radius_clock_le {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hr₂ : r ≤ a/2) : clock a r ≤ a := by
  have ap := zero_lt_one.trans ha
  have N := log_normalizer_le_one ap
  have C := (correction_bounds ap hr.le).2
  have L := Real.log_le_sub_one_of_pos hr
  unfold clock
  rw [Real.log_mul (show normalizer a ≠ 0 from (Real.exp_pos _).ne') hr.ne']
  linarith only [N,C,L,hr₂]

theorem barnes_half_radius_bounds {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hr₂ : r ≤ a/2)
    (hh : 1 ≤ clock a r) :
    let h := clock a r
    let ρ := betaClockNorm h
    let A := barnesCurvature (1+a) (Real.sqrt (a*r))
    ρ ≤ (233/100)*a ∧ ρ < (3/4)*(Real.pi*a) ∧ 3/10 ≤ h/ρ ∧ a ≤ A ∧ A ≤ 3*a := by
  let h := clock a r
  let ρ := betaClockNorm h
  let Y := Real.sqrt (a*r)
  let A := barnesCurvature (1+a) Y
  have ap := zero_lt_one.trans ha
  have hp : 0 < h := zero_lt_one.trans_le hh
  have ρp : 0 < ρ := betaClockNorm_pos h
  have a₁ := barnes_half_radius_a_gt ha hr hr₂ hh
  have a₂ := barnes_half_radius_clock_le ha hr hr₂
  have piu : Real.pi ≤ (21/10)*a := by
    have P : Real.pi < (315/100:ℝ) := Real.pi_lt_d4.trans_le (by norm_num)
    linarith only [P,a₁]
  have B : ρ ≤ (233/100)*a := by
    apply (sq_le_sq₀ ρp.le (by positivity)).mp
    rw [betaClockNorm_sq]
    have E := pow_le_pow_left₀ Real.pi_pos.le piu 2
    have L := pow_le_pow_left₀ hp.le a₂ 2
    nlinarith only [E,L,sq_nonneg a]
  refine ⟨B,B.trans_lt ?_,?_,?_,?_⟩
  · have p : (233/100:ℝ) < (3/4)*Real.pi := by linarith only [Real.pi_gt_d2]
    exact (mul_lt_mul_of_pos_right p ap).trans_eq (by ring)
  · apply (le_div_iff₀ ρp).mpr
    have P : ρ ≤ (10/3)*h := by
      apply (sq_le_sq₀ ρp.le (by positivity)).mp
      rw [betaClockNorm_sq]
      have Q := pow_le_pow_left₀ Real.pi_pos.le (show Real.pi ≤ (315/100:ℝ) from
        Real.pi_lt_d4.le.trans (by norm_num)) 2
      have H := pow_le_pow_left₀ zero_le_one hh 2
      nlinarith only [Q,H]
    linarith only [P]
  · change a ≤ Real.sqrt ((1+a)^2+4*Y^2)
    apply (Real.le_sqrt ap.le (by positivity)).mpr
    nlinarith only [sq_nonneg Y,ha]
  · change Real.sqrt ((1+a)^2+4*Y^2) ≤ 3*a
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [show Y^2 = a*r from Real.sq_sqrt (mul_nonneg ap.le hr.le)]
    have E := mul_le_mul_of_nonneg_left hr₂ ap.le
    have F := pow_le_pow_left₀ (show 0 ≤ 1+a by positivity) (show 1+a ≤ 2*a by linarith only [ha]) 2
    nlinarith only [E,F,sq_nonneg a]

theorem barnes_phase_reflection {h : ℝ} (hh : 0 < h) :
    (((-h:ℝ):ℂ)+(Real.pi:ℂ)*I).arg = Real.pi-Real.arctan (Real.pi/h) := by
  let z := (h:ℂ)+(Real.pi:ℂ)*I
  have p : 0 < z.im := by simp only [z,add_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,zero_mul,add_zero,zero_add]; exact Real.pi_pos
  have c : conj z = (h:ℂ)-(Real.pi:ℂ)*I := by simp [z,sub_eq_add_neg,mul_neg]
  have zn : z.arg ≠ Real.pi := (arg_lt_pi_iff.mpr (Or.inr p.ne')).ne
  have H := arg_neg_eq_arg_add_pi_of_im_neg (x := conj z) (by simpa only [conj_im,neg_lt_zero] using p)
  rw [arg_conj,ite_eq_right zn,show -conj z = ((-h:ℝ):ℂ)+(Real.pi:ℂ)*I by rw [c,ofReal_neg]; ring] at H
  have S : (leftBetaRay h 1).arg = z.arg := by
    have e : leftBetaRay h 1 = ((betaClockNorm h)⁻¹:ℝ)*z := by
      unfold leftBetaRay z
      push_cast
      ring
    rw [e,Complex.arg_real_mul _ (inv_pos.mpr (betaClockNorm_pos h))]
  rw [← S,arg_leftBetaRay hh (by norm_num : (0:ℝ) < 1)] at H
  exact H.trans (by ring)

end GLZ.WaveNodes
