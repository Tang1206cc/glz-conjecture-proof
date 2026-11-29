module

public import GLZ.BinetMomentSector
public import GLZ.BinetMomentNearZero
public import GLZ.BinetRationalScale

/-! The logarithm of the exterior Gamma ratio inherits the Binet
sector and retains a positive scale difference at small radius. -/

@[expose] public section

namespace GLZ.Binet

open Complex MeasureTheory Set Filter

noncomputable def scaleMomentDifference (a b : ℝ) (z : ℂ) : ℂ :=
  moment 0 ((a:ℂ)*z)-moment 0 ((b:ℂ)*z)

private noncomputable def scaleDerivative (z : ℂ) (t : ℝ) : ℂ :=
  ((Real.exp t:ℂ)*z)*moment 1 ((Real.exp t:ℂ)*z)

private theorem scalePoint_parts (z : ℂ) (t : ℝ) :
    ((Real.exp t:ℂ)*z).re = Real.exp t*z.re ∧ ((Real.exp t:ℂ)*z).im = Real.exp t*z.im := by
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,and_self]

private theorem continuous_scaleDerivative {z : ℂ} (hz : 0 < z.re) : Continuous (scaleDerivative z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have wp : 0 < ((Real.exp t:ℂ)*z).re := (scalePoint_parts z t).1.symm ▸ mul_pos (Real.exp_pos _) hz
  have d := (moment_deriv wp 1).continuousAt
  have c : ContinuousAt (fun x : ℝ => (Real.exp x:ℂ)*z) t := by fun_prop
  exact c.mul (ContinuousAt.comp (f := fun x : ℝ => (Real.exp x:ℂ)*z) d c)

private theorem scaleMomentDifference_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    scaleMomentDifference a b z = ∫ t in Real.log a..Real.log b, scaleDerivative z t := by
  let w (t : ℝ) := (Real.exp t:ℂ)*z
  let F (t : ℝ) := moment 0 (w t)
  have d (t : ℝ) : HasDerivAt F (-scaleDerivative z t) t := by
    have wp : 0 < (w t).re := (scalePoint_parts z t).1.symm ▸ mul_pos (Real.exp_pos _) hz
    have k : HasDerivAt w (w t) t := ((Real.hasDerivAt_exp t).ofReal_comp).mul_const z
    have E := (moment_deriv wp 0).comp t k
    simpa only [F,Function.comp_def,scaleDerivative,Nat.zero_add,neg_mul,mul_comm (moment 1 (w t))] using E
  have s : IntervalIntegrable (fun t => -scaleDerivative z t) volume (Real.log a) (Real.log b) :=
    (continuous_scaleDerivative hz).neg.intervalIntegrable _ _
  have J := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) s
  rw [intervalIntegral.integral_neg] at J
  unfold F w at J
  rw [Real.exp_log ha,Real.exp_log hb] at J
  unfold scaleMomentDifference
  linear_combination J

theorem scaleMomentDifference_sector {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz : 0 < z.re) :
    InRightSector (|z.im|/z.re) (scaleMomentDifference a b z) := by
  have hb := ha.trans_le hab
  have hlog := Real.log_le_log ha hab
  rw [scaleMomentDifference_eq_integral ha hb hz,intervalIntegral.integral_of_le hlog]
  apply InRightSector.integral ((continuous_scaleDerivative hz).intervalIntegrable (Real.log a) (Real.log b)).1
  filter_upwards [] with t
  have w := scalePoint_parts z t
  have wp : 0 < ((Real.exp t:ℂ)*z).re := w.1.symm ▸ mul_pos (Real.exp_pos _) hz
  have U := binet_logarithmic_derivative_sector wp
  have e : |((Real.exp t:ℂ)*z).im|/((Real.exp t:ℂ)*z).re = |z.im|/z.re := by
    rw [w.1,w.2,abs_mul,abs_of_nonneg (Real.exp_pos _).le,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  rwa [e] at U

theorem scaleMomentDifference_re_near_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℂ} (hz : 0 < z.re)
    (hc : (3/10)*‖z‖ ≤ z.re) (hs : b*‖z‖ ≤ 1/200) :
    (1/4)*(1-a/b) ≤ (scaleMomentDifference a b z).re := by
  have hb := ha.trans_le hab
  have hlog := Real.log_le_log ha hab
  let G := scaleDerivative z
  have cg := continuous_scaleDerivative hz
  have cR : Continuous (fun t => (G t).re) := continuous_re.comp cg
  have r (t : ℝ) (ht : t ∈ Icc (Real.log a) (Real.log b)) : 1/4 ≤ (G t).re := by
    let w := (Real.exp t:ℂ)*z
    have E : w.re = Real.exp t*z.re := (scalePoint_parts z t).1
    have wp : 0 < w.re := E.symm ▸ mul_pos (Real.exp_pos _) hz
    have W : ‖w‖ = Real.exp t*‖z‖ := by
      unfold w
      rw [norm_mul,norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    have h₀ : Real.exp t ≤ b := (Real.exp_le_exp.mpr ht.2).trans_eq (Real.exp_log hb)
    have wc : (3/10)*‖w‖ ≤ w.re := by
      rw [W,E]
      nlinarith only [mul_le_mul_of_nonneg_left hc (Real.exp_pos t).le]
    have ws : ‖w‖ ≤ 1/200 := by rw [W]; exact (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)).trans hs
    exact binet_logarithmic_derivative_near_zero wp wc ws
  have J := intervalIntegral.integral_mono_on (μ := volume) hlog
    (continuous_const.intervalIntegrable (Real.log a) (Real.log b)) (cR.intervalIntegrable _ _) r
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hlog] at J
  have iG := (cg.intervalIntegrable (μ := volume) (Real.log a) (Real.log b)).1
  have E := Complex.reCLM.integral_comp_comm iG
  simp only [Complex.reCLM_apply] at E
  rw [E,← intervalIntegral.integral_of_le hlog,← scaleMomentDifference_eq_integral ha hb hz] at J
  have L := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at L
  nlinarith only [J,L]

end GLZ.Binet
