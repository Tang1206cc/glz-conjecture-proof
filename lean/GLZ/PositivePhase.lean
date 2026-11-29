module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.MeanValue

/-! The turning-point and integer-phase test locations on the positive axis.
The Airy coordinate is cubed so the defining equation only uses integer powers. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set

noncomputable def sigma (c : ℝ) := (Real.sqrt (1+4*c))⁻¹

theorem sigma_mem {c : ℝ} (hc : 0 < c) : sigma c ∈ Ioo (0:ℝ) 1 := by
  have hs : 1 < Real.sqrt (1+4*c) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*c by linarith),Real.sqrt_nonneg (1+4*c)]
  exact ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hs⟩

noncomputable def turnIntegral (s : ℝ) := ∫ t in (0:ℝ)..s, -Real.log (1-t^2)

theorem turnIntegral_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < turnIntegral s := by
  have argpos (t : ℝ) (h : t ∈ Icc (0:ℝ) s) : 0 < 1-t^2 := by
    nlinarith [mul_pos (sub_pos.mpr (h.2.trans_lt hs.2)) (show 0 < 1+t by linarith [h.1])]
  apply intervalIntegral.integral_pos hs.1
  · exact ((continuousOn_const.sub (continuousOn_id.pow 2)).log
      (fun t ht => (argpos t ht).ne')).neg
  · intro t ht
    exact neg_nonneg.mpr (Real.log_nonpos (argpos t ⟨ht.1.le,ht.2⟩).le (by nlinarith [sq_nonneg t]))
  · refine ⟨s,⟨hs.1.le,le_rfl⟩,neg_pos.mpr (Real.log_neg (argpos _ ⟨hs.1.le,le_rfl⟩) ?_)⟩
    nlinarith [sq_pos_of_pos hs.1]

noncomputable def width (A s v : ℝ) := v*(A-2*s*Real.log v)

theorem continuous_width (A s : ℝ) : Continuous (width A s) := by
  have e : width A s = fun v => v*A-(2*s)*(v*Real.log v) := by funext v; unfold width; ring
  rw [e]
  exact (continuous_id.mul continuous_const).sub (continuous_const.mul Real.continuous_mul_log)

theorem width_pos {A s v : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hv : v ∈ Ioc (0:ℝ) 1) :
    0 < width A s v := by
  apply mul_pos hv.1
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*s by linarith) (Real.log_nonpos hv.1.le hv.2)]

theorem width_deriv (A s : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (width A s) (A-2*s*(Real.log v+1)) v := by
  rw [show width A s = fun x => x*A-(2*s)*(x*Real.log x) by funext x; unfold width; ring]
  have H := ((hasDerivAt_id v).mul_const A).sub ((Real.hasDerivAt_mul_log hv.ne').const_mul (2*s))
  change HasDerivAt (fun x : ℝ => x*A-2*s*(x*Real.log x)) _ v at H
  simpa only [one_mul] using H

private theorem width_ratio_increases {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    StrictMonoOn (fun v => width A s v/(1-v)) (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
  · exact (continuous_width A s).continuousOn.div (continuousOn_const.sub continuousOn_id)
      (fun v hv => (sub_pos.mpr hv.2).ne')
  intro v hv
  rw [interior_Ioo] at hv
  have H := (width_deriv A s hv.1).div ((hasDerivAt_const v 1).sub (hasDerivAt_id v))
    (sub_pos.mpr hv.2).ne'
  change 0 < deriv (width A s / ((fun _ : ℝ => (1:ℝ))-id)) v
  rw [H.deriv]
  apply div_pos _ (sq_pos_of_ne_zero (sub_pos.mpr hv.2).ne')
  have h := mul_nonneg (show 0 ≤ 2*s by linarith)
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hv.1))
  dsimp [width]
  nlinarith

noncomputable def airyCube (A s m v : ℝ) := 8*m^2*(1-v)^3 / (width A s v)^2

theorem airy_decreases {A s m : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hm : 0 < m) :
    StrictAntiOn (airyCube A s m) (Ioo (0:ℝ) 1) := by
  let K (v : ℝ) := width A s v/(1-v)
  have kp {v : ℝ} (h : v ∈ Ioo (0:ℝ) 1) : 0 < K v :=
    div_pos (width_pos hA hs ⟨h.1,h.2.le⟩) (sub_pos.mpr h.2)
  have eq {v : ℝ} (h : v ∈ Ioo (0:ℝ) 1) : airyCube A s m v = 8*m^2*((1-v)/(K v)^2) := by
    unfold airyCube K
    field_simp [(sub_pos.mpr h.2).ne',(width_pos hA hs ⟨h.1,h.2.le⟩).ne']
  intro x hx y hy hxy
  rw [eq hx,eq hy]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have step : K x < K y := width_ratio_increases hA hs hx hy hxy
  exact div_lt_div₀ (sub_lt_sub_left hxy 1) (by nlinarith [mul_pos (sub_pos.mpr step) (add_pos (kp hx) (kp hy))])
    (sub_pos.mpr hx.2).le (sq_pos_of_pos (kp hx))

theorem airy_unique {A s m u : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hm : 0 < m) (hu : 0 < u) :
    ∃! v : ℝ, v ∈ Ioo (0:ℝ) 1 ∧ airyCube A s m v = u := by
  let f (v : ℝ) := u*(width A s v)^2-8*m^2*(1-v)^3
  have ct : Continuous f := ((continuous_const.mul ((continuous_width A s).pow 2))).sub
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 3))
  have middle : (0:ℝ) ∈ Ioo (f 0) (f 1) := by
    simp [f,width]
    constructor <;> positivity
  obtain ⟨v,hv,he⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) ct.continuousOn middle
  have eq : airyCube A s m v = u := by
    apply (div_eq_iff (pow_ne_zero 2 (width_pos hA hs ⟨hv.1,hv.2.le⟩).ne')).mpr
    dsimp only [f] at he
    linarith
  exact ⟨v,⟨hv,eq⟩,fun y hy => (airy_decreases hA hs hm).injOn hy.1 hv (hy.2.trans eq.symm)⟩

end GLZ.PositivePhase
