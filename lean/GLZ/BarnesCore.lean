module

public import GLZ.BarnesSplit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! After reflection, the split kernel is a bounded Gamma ratio times
the translated Barnes integral, with the original clock in its exponent. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet GLZ.NegativeClock

noncomputable def barnesSplitWave (a Y : ℝ) (w : ℂ) : ℂ :=
  barnesRawWave a Y (-w)+Complex.exp (barnesPeriodicPhase 1 w)*(a:ℂ)*
    barnesRawWave a⁻¹ (Y/a) ((a:ℂ)*w)

noncomputable def barnesCore (a r : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt a:ℂ)*Complex.exp (-((clock a r:ℂ)-(Real.pi:ℂ)*I)*w)*
    scaleStirling 1 a w*barnesPeriodic a w*barnesSaddleIntegral (1+a) (Real.sqrt (a*r)) w

private theorem gamma_reflect_one_sub {v : ℂ} (hi : v.im ≠ 0) :
    Gamma (1-v) = (Real.pi:ℂ)*v/(Gamma (1+v)*Complex.sin ((Real.pi:ℂ)*v)) := by
  have hn : v ≠ 0 := fun h => hi (by rw [h,zero_im])
  have sn := sin_pi_mul_ne_of_im hi
  have gn := gamma_one_add_ne_of_im hi
  have H := (eq_div_iff sn).mp (Gamma_mul_Gamma_one_sub v)
  apply (eq_div_iff (mul_ne_zero gn sn)).mpr
  rw [show Gamma (1+v) = v*Gamma v by rw [add_comm 1]; exact Gamma_add_one v hn]
  linear_combination v*H

theorem barnesSplitWave_eq_neg_core {a r : ℝ} (ha : 1 < a) (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) (hi : 0 < w.im) :
    barnesSplitWave a (Real.sqrt (a*r)) w = -barnesCore a r w := by
  let B := 1+a
  let Y := Real.sqrt (a*r)
  let V := (Y:ℂ)*w
  let t : ℂ := ((a-1:ℝ):ℂ)*w
  let ν := (B:ℂ)*w
  let u := (a:ℂ)*w
  let J := barnesSaddleIntegral B Y w
  let C := barnesCurvature B Y-B*barnesCenter B Y
  let D := barnesLinearClock a Y
  have ap : 0 < a := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have wn : w ≠ 0 := fun e => hi.ne' (by rw [e,zero_im])
  have ui : u.im ≠ 0 := by
    change (((a:ℂ)*w).im) ≠ 0
    rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact (mul_pos ap hi).ne'
  have sn := sin_pi_mul_ne_of_im ui
  have gn := gamma_one_add_ne_of_im ui
  have γ := Gamma_add_one w wn
  have Bv : (B:ℂ) = (1:ℂ)+(a:ℂ) := by simp [B]
  have Jv : besselCoshIntegral ν (2*V) = Complex.exp (-(C:ℂ)*w)*J := by
    have e : (2:ℂ)*V = ((2*Y:ℝ):ℂ)*w := by unfold V; push_cast; ring
    rw [e,besselCoshIntegral_eq_barnes B yp]
  have P : V^t = (Y:ℂ)^t*w^t := by
    apply Complex.mul_cpow
    simpa only [arg_ofReal_of_nonneg yp.le,zero_add] using w.arg_mem_Ioc
  have F : V^t*Gamma w*Gamma (1-u)*(Complex.sin ((Real.pi:ℂ)*ν)/(Real.pi:ℂ)) =
      ((a:ℂ)*(Y:ℂ)^t*w^t*(Gamma (1+w)/Gamma (1+u)))*
        (Complex.sin ((Real.pi:ℂ)*ν)/Complex.sin ((Real.pi:ℂ)*u)) := by
    rw [gamma_reflect_one_sub ui,show Gamma (1+w) = w*Gamma w by rwa [add_comm 1],P]
    have ueq : u = (a:ℂ)*w := rfl
    generalize (Y:ℂ)^t = K
    generalize w^t = L
    generalize Gamma (1+u) = G at gn ⊢
    generalize Complex.sin ((Real.pi:ℂ)*u) = S at sn ⊢
    rw [ueq]
    field_simp [gn,sn,ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring
  have Q : Complex.sin ((Real.pi:ℂ)*ν)/Complex.sin ((Real.pi:ℂ)*u) =
      Complex.exp (-((Real.pi:ℂ)*w)*I)*barnesPeriodic a w := by
    unfold ν u
    rw [show (Real.pi:ℂ)*((B:ℂ)*w) = (Real.pi:ℂ)*((a+1:ℝ):ℂ)*w by unfold B; push_cast; ring,
      ← mul_assoc,barnesPeriodic_sine_ratio ap hi]
  have R : (a:ℂ)*(Y:ℂ)^t*w^t*(Gamma (1+w)/Gamma (1+u)) =
        (Real.sqrt a:ℂ)*Complex.exp ((D:ℂ)*w)*scaleStirling 1 a w := barnes_gamma_ratio ap yp wn
  have E : Complex.exp (barnesPeriodicPhase 1 w)*Complex.exp ((D:ℂ)*w)*
      Complex.exp (-((Real.pi:ℂ)*w)*I)*Complex.exp (-(C:ℂ)*w) =
      Complex.exp (-((clock a r:ℂ)-(Real.pi:ℂ)*I)*w) := by
    rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    have K : C-D = clock a r := barnes_saddle_clock ha hr
    have H := congrArg Complex.ofReal K
    rw [ofReal_sub] at H
    unfold barnesPeriodicPhase
    rw [ofReal_one,mul_one]
    linear_combination -w*H
  have L := barnes_bessel_split ap yp hw hi
  dsimp only at L
  rw [← Bv] at L
  change barnesSplitWave a Y w = -Complex.exp (barnesPeriodicPhase 1 w)*
    (V^t*Gamma w*Gamma (1-u))*
      (Complex.sin ((Real.pi:ℂ)*ν)*besselCoshIntegral ν (2*V)/(Real.pi:ℂ)) at L
  change barnesSplitWave a Y w =
    -((Real.sqrt a:ℂ)*Complex.exp (-((clock a r:ℂ)-(Real.pi:ℂ)*I)*w)*
      scaleStirling 1 a w*barnesPeriodic a w*J)
  rw [L,Jv]
  calc
    _ = -(Complex.exp (barnesPeriodicPhase 1 w)*Complex.exp (-(C:ℂ)*w)*J)*
        (V^t*Gamma w*Gamma (1-u)*(Complex.sin ((Real.pi:ℂ)*ν)/(Real.pi:ℂ))) := by ring
    _ = -(Real.sqrt a:ℂ)*(Complex.exp (barnesPeriodicPhase 1 w)*Complex.exp ((D:ℂ)*w)*
          Complex.exp (-((Real.pi:ℂ)*w)*I)*Complex.exp (-(C:ℂ)*w))*
        scaleStirling 1 a w*barnesPeriodic a w*J := by
      rw [F,Q,R]
      ring
    _ = _ := by rw [E]; ring

end GLZ.WaveNodes
