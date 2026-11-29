module

public import GLZ.DoubleGammaKernel
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The Cauchy majorant for the double Gamma kernel vanishes at the
origin, giving a nonempty starting interval at the exterior end. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Filter Metric Set
open scoped Topology

theorem kernelRate_tendsto_zero (A B : ℝ) : Tendsto (kernelRate A B) (𝓝 0) (𝓝 0) := by
  let F (a s : ℝ) := |(a*s)*Real.log (a*s)|
  have C (a : ℝ) : Continuous (F a) :=
    (Real.continuous_mul_log.comp (continuous_id.const_mul a)).abs
  have c (a : ℝ) : Tendsto (F a) (𝓝 0) (𝓝 0) := by
    simpa only [F,mul_zero,zero_mul,abs_zero] using (C a).continuousAt.tendsto (x := (0:ℝ))
  have absB (s : ℝ) : ‖kernelRate A B s‖ ≤ |9*(A+B)*s|+F A s+F B s := by
    have P : kernelRate A B s = 9*(A+B)*s+(A*s) * |Real.log (A*s)|+(B*s) * |Real.log (B*s)| := by
      unfold kernelRate
      ring
    rw [P,Real.norm_eq_abs]
    let x : ℝ := 9*(A+B)*s
    let y : ℝ := (A*s) * |Real.log (A*s)|
    let z : ℝ := (B*s) * |Real.log (B*s)|
    have h : |x+y+z| ≤ |x|+|y|+|z| :=
      (abs_add_le (x+y) z).trans (add_le_add (abs_add_le x y) (le_refl |z|))
    simpa only [x,y,z,F,abs_mul,abs_abs] using h
  have W : Tendsto (fun s : ℝ => |9*(A+B)*s|+F A s+F B s) (𝓝 0) (𝓝 0) := by
    have L := (((continuous_id.const_mul (9*(A+B))).abs).continuousAt.tendsto (x := (0:ℝ))).add (c A)
    simpa only [id_eq,mul_zero,abs_zero,add_zero] using L.add (c B)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) absB W

theorem exterior_rate_lt_one_near_zero (A B : ℝ) :
    ∃ ε > 0, ∀ b : ℝ, 0 < b → b < ε → kernelRate A B (2*b) < 1 := by
  have H : Tendsto (fun b : ℝ => kernelRate A B (2*b)) (𝓝 0) (𝓝 0) := by
    have p : Tendsto (fun b : ℝ => 2*b) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,mul_zero] using (continuous_id.const_mul (2:ℝ)).continuousAt.tendsto (x := (0:ℝ))
    exact (kernelRate_tendsto_zero A B).comp p
  obtain ⟨ε,hε,E⟩ := Metric.eventually_nhds_iff.mp (H.eventually_lt_const (zero_lt_one : (0:ℝ) < 1))
  exact ⟨ε,hε,fun b hb hb' => E (by rw [Real.dist_eq,sub_zero,abs_of_pos hb]; exact hb')⟩

end GLZ.ExteriorGamma
