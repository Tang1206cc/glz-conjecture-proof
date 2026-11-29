module

public import GLZ.BetaClock
public import GLZ.PositiveReflection
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The large-radius Gamma saddle uses the same clock as the initial
negative-axis probes. Its stationary value is identified algebraically. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.PositivePhase

noncomputable def exteriorVelocityGap (a κ : ℝ) : ℝ :=
  κ*((1-a⁻¹)*(1-Real.log κ)-a⁻¹*Real.log a)

noncomputable def exteriorStation (a κ : ℝ) : ℝ :=
  Real.arsinh (κ*(1+a⁻¹)/2)

noncomputable def exteriorStationaryValue (a κ : ℝ) : ℝ :=
  2*Real.cosh (exteriorStation a κ)-κ*(1+a⁻¹)*exteriorStation a κ

theorem exteriorVelocityGap_eq_clock {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    reflectionClock (a-1) (1-a⁻¹) (κ/(a-1)) = exteriorVelocityGap a κ := by
  have ap : 0 < a := zero_lt_one.trans ha
  have bp : 0 < a-1 := sub_pos.mpr ha
  have n : 1-a⁻¹ = (a-1)*a⁻¹ := by
    rw [sub_mul,one_mul,mul_inv_cancel₀ ap.ne']
  unfold reflectionClock exteriorVelocityGap
  rw [Real.log_div hk.ne' bp.ne',n,Real.log_mul bp.ne' (inv_pos.mpr ap).ne',
    Real.log_inv]
  field_simp [ap.ne',bp.ne'] <;> ring

theorem exteriorStationaryValue_eq_clock_of_pos {a κ : ℝ} (ap : 0 < a) (hk : 0 < κ) :
    exteriorStationaryValue a κ-exteriorVelocityGap a κ = (κ*a⁻¹)*clock a (a/κ^2) := by
  let b := a⁻¹
  let r := a/κ^2
  let κb := κ*b
  let y := κ*(1+b)/2
  let u := Real.arsinh y
  let d := Real.sqrt (1+y^2)
  have bp : 0 < b := inv_pos.mpr ap
  have bp' : 0 < 1+b := by positivity
  have yp : 0 < y := by unfold y; positivity
  have dp : 0 < d := by unfold d; positivity
  have rp : 0 < r := div_pos ap (pow_pos hk _)
  have hb : a*b = 1 := mul_inv_cancel₀ ap.ne'
  have e : κb*(1+a) = 2*y := by
    unfold κb y
    linear_combination κ*hb
  have R : 1+4*a*r/(1+a)^2 = (1+y^2)/y^2 := by
    unfold r y b
    field_simp [hk.ne', ap.ne', show 1+a ≠ 0 by positivity] <;> ring
  have root : Real.sqrt (1+4*a*r/(1+a)^2) = d/y := by
    rw [R,Real.sqrt_div (by positivity),Real.sqrt_sq_eq_abs,abs_of_pos yp]
  have l₀ : Real.log (1+d/y) = u-Real.log y := by
    have h : 1+d/y = (y+d)/y := by field_simp [yp.ne'] <;> ring
    rw [h,Real.log_div (add_pos yp dp).ne' yp.ne']
    rfl
  have l₁ : Real.log 2+Real.log y = Real.log κ+Real.log (1+b) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) yp.ne',
      ← Real.log_mul hk.ne' bp'.ne']
    congr 1
    unfold y
    ring
  have l₂ : Real.log r = Real.log a-2*Real.log κ := by
    unfold r
    rw [Real.log_div ap.ne' (pow_ne_zero _ hk.ne'),Real.log_pow]
    norm_num
  have l₃ : Real.log (normalizer a*r) =
      2-(1+a)*Real.log (1+b)+Real.log a-2*Real.log κ := by
    rw [normalizer,Real.log_mul (Real.exp_pos _).ne' rp.ne',Real.log_exp,l₂,one_div]
    ring
  have height : betaHeight a r = d/y-1+Real.log κ+Real.log (1+b)-u := by
    unfold betaHeight
    rw [root]
    change d/y-1+Real.log 2-Real.log (1+d/y) = _
    rw [l₀]
    linear_combination l₁
  change 2*Real.cosh u-κ*(1+b)*u-κ*((1-b)*(1-Real.log κ)-b*Real.log a) = κb*clock a r
  have cosh : Real.cosh u = d := Real.cosh_arsinh y
  rw [cosh]
  rw [clock,l₃,correction_closed ap rp.le,height,mul_add κb,← mul_assoc κb (1+a),e]
  have d₁ : y*(d/y) = d := mul_div_cancel₀ _ yp.ne'
  have q : 2*y = κ*(1+b) := by unfold y; ring
  unfold κb
  linear_combination -2*d₁ + (u+1-Real.log κ-Real.log (1+b))*q+
    κ*Real.log (1+b)*hb

theorem exteriorStationaryValue_eq_clock {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    exteriorStationaryValue a κ-exteriorVelocityGap a κ = (κ*a⁻¹)*clock a (a/κ^2) :=
  exteriorStationaryValue_eq_clock_of_pos (zero_lt_one.trans ha) hk

theorem exteriorSaddlePhase_eq_clock {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    ((exteriorStationaryValue a κ-exteriorVelocityGap a κ:ℝ):ℂ)-
      ((Real.pi*κ*a⁻¹:ℝ):ℂ)*I =
      ((κ*a⁻¹:ℝ):ℂ)*((clock a (a/κ^2):ℂ)-(Real.pi:ℂ)*I) := by
  rw [exteriorStationaryValue_eq_clock ha hk]
  push_cast
  ring

end GLZ.WaveNodes
