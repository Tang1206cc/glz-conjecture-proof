module

public import GLZ.PositiveContour
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The constant-imaginary contour has a globally bounded tangent.
The integral formula for the hyperbolic sine quotient handles the saddle. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter
open scoped Topology

theorem sinhCardinal_integral (v : ℝ) :
    sinhCardinal v = ∫ x in Icc (0:ℝ) 1, Real.cosh (v*x) := by
  by_cases hv : v = 0
  · simp [sinhCardinal,hv]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sinh (v*y)/v) (Real.cosh (v*x)) x := by
    have h := ((Real.hasDerivAt_sinh (v*x)).comp x ((hasDerivAt_id x).const_mul v)).div_const v
    change HasDerivAt (fun y : ℝ => Real.sinh (v*y)/v) _ x at h
    convert h using 1
    field_simp [hv]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable _ volume 0 1)]
  simp [sinhCardinal,hv]

noncomputable def sinhCardinalSlope (v : ℝ) : ℝ :=
  ∫ x in Icc (0:ℝ) 1, x*Real.sinh (v*x)

private theorem abs_sinh_le_cosh (v : ℝ) : |Real.sinh v| ≤ Real.cosh v := by
  rw [abs_le,Real.sinh_eq,Real.cosh_eq]
  constructor <;> linarith [Real.exp_pos v,Real.exp_pos (-v)]

private theorem slopeIntegrand_norm {x v : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ‖x*Real.sinh (v*x)‖ ≤ Real.cosh (v*x) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (abs_sinh_le_cosh _)

theorem sinhCardinal_derivative (v : ℝ) : HasDerivAt sinhCardinal (sinhCardinalSlope v) v := by
  let s := Metric.ball v 1
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F (y x : ℝ) := Real.cosh (y*x)
  let F' (y x : ℝ) := x*Real.sinh (y*x)
  have N : s ∈ 𝓝 v := Metric.ball_mem_nhds _ zero_lt_one
  have iF : Integrable (F v) μ := (by fun_prop : Continuous (F v)).continuousOn.integrableOn_Icc
  have mF (y : ℝ) : AEStronglyMeasurable (F y) μ := (by fun_prop : Continuous (F y)).aestronglyMeasurable
  have mF' : AEStronglyMeasurable (F' v) μ := (by fun_prop : Continuous (F' v)).aestronglyMeasurable
  have B : ∀ᵐ x ∂μ, ∀ y ∈ s, ‖F' y x‖ ≤ Real.cosh (|v|+1) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc (s := Icc (0:ℝ) 1) (μ := volume)] with x hx y hy
    have a : |y-v| < 1 := by simpa only [s,Metric.mem_ball,Real.dist_eq] using hy
    have b : |y| ≤ |v|+1 := by
      have h := abs_add_le (y-v) v
      rw [sub_add_cancel] at h
      linarith
    have c : |y*x| ≤ |v|+1 := by
      rw [abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans b
    have C : Real.cosh (y*x) ≤ Real.cosh (|v|+1) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ |v|+1)]
      exact c
    exact (slopeIntegrand_norm hx).trans C
  have ic : Integrable (fun _ : ℝ => Real.cosh (|v|+1)) μ :=
    (by fun_prop : Continuous (fun _ : ℝ => Real.cosh (|v|+1))).continuousOn.integrableOn_Icc
  have d (x y : ℝ) : HasDerivAt (fun u => F u x) (F' y x) y := by
    have h := (Real.hasDerivAt_cosh (y*x)).comp y ((hasDerivAt_id y).mul_const x)
    simpa only [F,F',id_eq,Function.comp_def,one_mul,mul_one,mul_comm] using h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le N
    (Eventually.of_forall mF) iF mF' B ic (ae_of_all _ fun x y _ => d x y)).2
  simpa only [F,F',μ,← sinhCardinal_integral,sinhCardinalSlope] using h

theorem norm_sinhCardinalSlope_le (v : ℝ) : ‖sinhCardinalSlope v‖ ≤ sinhCardinal v := by
  unfold sinhCardinalSlope
  rw [sinhCardinal_integral]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on
  · exact (by fun_prop : Continuous (fun x : ℝ => x*Real.sinh (v*x))).continuousOn.integrableOn_Icc.norm
  · exact (by fun_prop : Continuous (fun x : ℝ => Real.cosh (v*x))).continuousOn.integrableOn_Icc
  · exact measurableSet_Icc
  · intro x hx
    exact slopeIntegrand_norm hx

noncomputable def contourSpeed (ν v : ℝ) : ℝ :=
  ν*sinhCardinalSlope v/((sinhCardinal v)^2*Real.sqrt (1-(ν/sinhCardinal v)^2))

theorem contourAngle_derivative {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    HasDerivAt (contourAngle ν) (contourSpeed ν v) v := by
  let S := sinhCardinal v
  have Sp : 0 < S := zero_lt_one.trans_le (sinhCardinal_bounds v).1
  have P : ν/S ∈ Ioo (0:ℝ) 1 := ⟨div_pos hν.1 Sp,(div_lt_one Sp).mpr (hν.2.trans_le (sinhCardinal_bounds v).1)⟩
  have H : 0 < 1-(ν/S)^2 := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ P.2 P.1.le (by decide : (2:ℕ) ≠ 0))
  have D := (hasDerivAt_const v ν).div (sinhCardinal_derivative v) Sp.ne'
  have C := (Real.hasDerivAt_arccos (show ν/S ≠ -1 by linarith [P.1]) P.2.ne).comp v D
  change HasDerivAt (contourAngle ν) _ v at C
  convert C using 1
  change ν*sinhCardinalSlope v/(S^2*Real.sqrt (1-(ν/S)^2)) =
    (-(1/Real.sqrt (1-(ν/S)^2)))*((0*S-ν*sinhCardinalSlope v)/S^2)
  field_simp [Sp.ne',(Real.sqrt_pos.mpr H).ne']
  ring

theorem norm_contourSpeed_le {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    ‖contourSpeed ν v‖ ≤ ν/Real.sqrt (1-ν^2) := by
  let S := sinhCardinal v
  let D := Real.sqrt (1-(ν/S)^2)
  let d := Real.sqrt (1-ν^2)
  have S1 : 1 ≤ S := (sinhCardinal_bounds v).1
  have Sp : 0 < S := zero_lt_one.trans_le S1
  have dp : 0 < d := Real.sqrt_pos.mpr (sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ hν.2 hν.1.le (by decide : (2:ℕ) ≠ 0)))
  have q : ν/S ≤ ν := div_le_self hν.1.le S1
  have dt : d ≤ D := Real.sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (div_nonneg hν.1.le Sp.le) q 2) _)
  have Dp : 0 < D := dp.trans_le dt
  change |ν*sinhCardinalSlope v/(S^2*D)| ≤ ν/d
  rw [abs_div,abs_mul,abs_of_pos hν.1,abs_of_pos (mul_pos (sq_pos_of_pos Sp) Dp)]
  have hS := norm_sinhCardinalSlope_le v
  rw [Real.norm_eq_abs] at hS
  have T : S*d ≤ S^2*D := by
    have H := mul_le_mul S1 dt dp.le (by positivity : 0 ≤ S)
    calc
      _ = S*(1*d) := by ring
      _ ≤ S*(S*D) := mul_le_mul_of_nonneg_left H Sp.le
      _ = _ := by ring
  calc
    _ ≤ (ν*S)/(S*d) := div_le_div₀ (mul_nonneg hν.1.le Sp.le)
      (mul_le_mul_of_nonneg_left hS hν.1.le) (mul_pos Sp dp) T
    _ = _ := by field_simp [Sp.ne',dp.ne']

theorem contourSpeed_measurable {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) :
    Measurable (contourSpeed ν) := by
  have e : contourSpeed ν = deriv (contourAngle ν) := funext fun v => (contourAngle_derivative hν v).deriv.symm
  rw [e]
  exact measurable_deriv _

noncomputable def contourTangent (ν v : ℝ) : ℂ := 1+(contourSpeed ν v:ℂ)*I

theorem contourPoint_derivative {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    HasDerivAt (contourPoint ν) (contourTangent ν v) v := by
  have D : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
  exact (D.add ((contourAngle_derivative hν v).ofReal_comp.mul_const I)).sub_const _

theorem norm_contourTangent_le {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    ‖contourTangent ν v‖ ≤ 1+ν/Real.sqrt (1-ν^2) := by
  unfold contourTangent
  apply (norm_add_le _ _).trans
  simp only [norm_one,norm_mul,norm_I,mul_one,norm_real]
  linarith [norm_contourSpeed_le hν v]

end GLZ.PositivePhase
