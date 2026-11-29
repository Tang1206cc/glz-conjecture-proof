module

public import GLZ.WaveClock
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Closed form of the logarithmic clock and the reciprocal relation
used to put the two waves on the same Beta scale. -/

@[expose] public section

namespace GLZ.NegativeClock

open Real Set MeasureTheory

noncomputable def betaParameter (a r : ℝ) : ℝ := 2*Real.sqrt (a*r)/(1+a)

noncomputable def betaHeight (a r : ℝ) : ℝ :=
  let d := Real.sqrt (1+4*a*r/(1+a)^2)
  d-1+Real.log 2-Real.log (1+d)

private theorem betaHeight_derivative {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (1+a)*betaHeight a s) (rate a t) t := by
  let q (s : ℝ) := Real.sqrt (1+4*a*s/(1+a)^2)
  let v := (4*a/(1+a)^2)/(2*q t)
  have ap : 0 < 1+a := by positivity
  have zpos : 0 < 1+4*a*t/(1+a)^2 := by positivity
  have qp : 0 < q t := Real.sqrt_pos_of_pos zpos
  have L : HasDerivAt (fun t : ℝ => 1+4*a*t/(1+a)^2) (4*a/(1+a)^2) t := by
    simpa only [id_eq,mul_one] using! (((hasDerivAt_id t).const_mul (4*a)).div_const ((1+a)^2)).const_add 1
  have Q : HasDerivAt q v t := L.sqrt zpos.ne'
  have P : 0 < 1+q t := by positivity
  have h := ((((Q.sub_const 1).add_const (Real.log 2)).sub ((Q.const_add 1).log P.ne'))).const_mul (1+a)
  convert h using 1
  · rfl
  · change 2*a/((1+a)*(1+q t)) = (1+a)*(v-v/(1+q t))
    dsimp only [v]
    field_simp [ap.ne',qp.ne',P.ne']
    ring

theorem correction_closed {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    correction a r = (1+a)*betaHeight a r := by
  have c : Continuous (rate a) := by
    unfold rate
    fun_prop (disch := intro s; positivity)
  have D : ∀ t ∈ uIcc (0:ℝ) r, HasDerivAt (fun s => (1+a)*betaHeight a s) (rate a t) t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    exact betaHeight_derivative ha ht.1
  rw [correction,intervalIntegral.integral_eq_sub_of_hasDerivAt D (c.intervalIntegrable 0 r)]
  have e : betaHeight a 0 = 0 := by simp [betaHeight]; norm_num
  rw [e,mul_zero,sub_zero]

private theorem reciprocal_radical {a r : ℝ} (ha : 0 < a) :
    4*a⁻¹*r/(1+a⁻¹)^2 = 4*a*r/(1+a)^2 := by
  have ap : 0 < 1+a := by positivity
  have e : 1+a⁻¹ = (1+a)/a := by
    field_simp [ha.ne']
    ring
  rw [e]
  field_simp [ha.ne',ap.ne']

theorem betaParameter_reciprocal {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    betaParameter a⁻¹ r = betaParameter a r := by
  have h (b : ℝ) (hb : 0 < b) : betaParameter b r ^ 2 = 4*b*r/(1+b)^2 := by
    rw [betaParameter,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hb.le hr)]
    ring
  apply (sq_eq_sq₀ (by unfold betaParameter; positivity) (by unfold betaParameter; positivity)).mp
  rw [h _ (inv_pos.mpr ha),h _ ha,reciprocal_radical ha]

theorem correction_reciprocal {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    correction a r = a*correction a⁻¹ r := by
  rw [correction_closed ha hr,correction_closed (inv_pos.mpr ha) hr]
  have eq : betaHeight a⁻¹ r = betaHeight a r := by
    simp only [betaHeight,reciprocal_radical ha]
  rw [eq,← mul_assoc,mul_add,mul_one,mul_inv_cancel₀ ha.ne']
  ring

theorem clock_reciprocal_gap {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    clock a r-a*clock a⁻¹ r = (1+a)*Real.log a-(a-1)*(Real.log r+2) := by
  have u (b : ℝ) : Real.log (normalizer b*r) =
      2-(1+b)*Real.log (1+1/b)+Real.log r := by
    rw [Real.log_mul (show normalizer b ≠ 0 from (Real.exp_pos _).ne') hr.ne',normalizer,Real.log_exp]
  have e : 1+1/a = (1+a)/a := by
    field_simp [ha.ne']
    ring
  rw [clock,clock,correction_reciprocal ha hr.le,u,u,e,
    Real.log_div (by positivity : 1+a ≠ 0) ha.ne',one_div,inv_inv]
  have A : a*(1+a⁻¹) = 1+a := by
    field_simp [ha.ne']
    ring
  ring_nf at *
  linear_combination Real.log (1+a)*A

end GLZ.NegativeClock
