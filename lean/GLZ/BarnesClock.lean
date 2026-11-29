module

public import GLZ.BarnesSaddleIntegral
public import GLZ.NegativeExteriorClock
public import GLZ.BinetScale

/-! The stationary action after the Barnes split uses the original
negative-axis clock. The exterior scaling gives the identity exactly. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.Binet

noncomputable def barnesLinearClock (a Y : ℝ) : ℝ :=
  (a-1)*(1+Real.log Y)-a*Real.log a

theorem barnes_saddle_clock {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    let B := 1+a
    let Y := Real.sqrt (a*r)
    barnesCurvature B Y-B*barnesCenter B Y-barnesLinearClock a Y = clock a r := by
  let B := 1+a
  let Y := Real.sqrt (a*r)
  let κ := a/Y
  have ap := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have kp : 0 < κ := div_pos ap yp
  have y₂ : Y^2 = a*r := Real.sq_sqrt (mul_nonneg ap.le hr.le)
  have E : a/κ^2 = r := by
    unfold κ
    field_simp [ap.ne',yp.ne']
    linear_combination y₂
  have station : exteriorStation a κ = barnesCenter B Y := by
    unfold exteriorStation barnesCenter
    congr 1
    unfold κ B
    field_simp [ap.ne',yp.ne'] <;> ring
  have w : Y*(κ*a⁻¹) = 1 := by unfold κ; field_simp [ap.ne',yp.ne']
  have s : Y*κ*(1+a⁻¹) = B := by unfold κ B; field_simp [ap.ne',yp.ne'] <;> ring
  have J : Y*exteriorStationaryValue a κ = barnesCurvature B Y-B*barnesCenter B Y := by
    rw [exteriorStationaryValue,station]
    calc
      _ = (2*Y*Real.cosh (barnesCenter B Y))-(Y*κ*(1+a⁻¹))*barnesCenter B Y := by ring
      _ = _ := by rw [barnesCenter_cosh B yp,s]
  have V : Y*exteriorVelocityGap a κ = barnesLinearClock a Y := by
    unfold exteriorVelocityGap barnesLinearClock κ
    rw [Real.log_div ap.ne' yp.ne']
    field_simp [ap.ne',yp.ne'] <;> ring
  have R := congrArg (fun x : ℝ => Y*x) (exteriorStationaryValue_eq_clock ha kp)
  change Y*(exteriorStationaryValue a κ-exteriorVelocityGap a κ) =
    Y*((κ*a⁻¹)*clock a (a/κ^2)) at R
  rw [E,mul_sub,J,V,← mul_assoc,w,one_mul] at R
  exact R

theorem barnes_gamma_ratio {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {w : ℂ} (hw : w ≠ 0) :
    let t := ((a-1:ℝ):ℂ)*w
    (a:ℂ)*(Y:ℂ)^t*w^t*(Gamma (1+w)/Gamma (1+(a:ℂ)*w)) =
      (Real.sqrt a:ℂ)*Complex.exp ((barnesLinearClock a Y:ℂ)*w)*scaleStirling 1 a w := by
  let t := ((a-1:ℝ):ℂ)*w
  let E := (barnesLinearClock a Y:ℂ)*w
  let G := Gamma (1+w)/Gamma (1+(a:ℂ)*w)
  have p : (Y:ℂ)^t*w^t = Complex.exp (E-scaleExponent 1 a w) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hY.ne'),Complex.cpow_def_of_ne_zero hw,
      ← Complex.exp_add,← Complex.ofReal_log hY.le]
    congr 1
    unfold E t scaleExponent barnesLinearClock
    rw [Real.log_one,mul_zero,zero_sub]
    push_cast
    ring
  have A : (Real.sqrt a:ℂ)*(Real.sqrt a:ℂ) = (a:ℂ) := by
    rw [← pow_two,← ofReal_pow,Real.sq_sqrt ha.le]
  change (a:ℂ)*(Y:ℂ)^t*w^t*G = (Real.sqrt a:ℂ)*Complex.exp E*scaleStirling 1 a w
  calc
    _ = (a:ℂ)*Complex.exp (E-scaleExponent 1 a w)*G := by rw [mul_assoc (a:ℂ),p]
    _ = (Real.sqrt a:ℂ)*(Real.sqrt a:ℂ)*Complex.exp E*Complex.exp (-scaleExponent 1 a w)*G := by
      rw [A,sub_eq_add_neg,Complex.exp_add,mul_assoc (a:ℂ)]
      ring
    _ = _ := by unfold scaleStirling G; simp only [div_one,ofReal_one,one_mul]; ring

end GLZ.WaveNodes
