module

public import GLZ.PositiveKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The Gamma amplitude on the tilted radial contour is uniformly
controlled by its value on the positive real axis. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set GLZ.Binet

private noncomputable def verticalGammaPoint (a v : ℝ) : ℂ :=
  (a:ℂ)*(1+(v:ℂ)*I)

private theorem verticalGammaPoint_re (a v : ℝ) : (verticalGammaPoint a v).re = a := by
  simp [verticalGammaPoint,mul_re]

private theorem verticalMoment_derivative {a : ℝ} (ha : 0 < a) (v : ℝ) :
    HasDerivAt (fun s => moment 0 (verticalGammaPoint a s))
      (-(moment 1 (verticalGammaPoint a v))*((a:ℂ)*I)) v := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 v := Complex.ofRealCLM.hasDerivAt
  have D : HasDerivAt (verticalGammaPoint a) ((a:ℂ)*I) v := by
    change HasDerivAt (fun s : ℝ => (a:ℂ)*(1+(s:ℂ)*I)) ((a:ℂ)*I) v
    simpa only [one_mul] using (((h.mul_const I).const_add 1).const_mul (a:ℂ))
  have hp : 0 < (verticalGammaPoint a v).re := by rw [verticalGammaPoint_re]; exact ha
  exact (moment_deriv hp 0).comp v D

private theorem norm_verticalMoment_derivative_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    ‖-(moment 1 (verticalGammaPoint a v))*((a:ℂ)*I)‖ ≤ 1/2 := by
  let z := verticalGammaPoint a v
  have r : z.re = a := verticalGammaPoint_re a v
  have L := norm_mul_moment_one (z := z) (r ▸ ha)
  rw [norm_mul,norm_neg,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg ha.le]
  have U : a ≤ ‖z‖ := r ▸ re_le_norm z
  change ‖moment 1 z‖*a ≤ 1/2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right U (norm_nonneg _)).trans (by simpa only [norm_mul] using L)

theorem norm_reflectionAmplitude_tilt_le {A B b t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (ht : 0 < t) :
    ‖reflectionAmplitude A B b ((1+I)*(t:ℂ))‖ ≤ 3*gammaWeight (A*b) (B*b) t := by
  let a := A*b*t
  let g := B*b*t
  let T (v : ℝ) := moment 0 (verticalGammaPoint a v)-moment 0 (verticalGammaPoint g v)
  let D (v : ℝ) := -(moment 1 (verticalGammaPoint a v))*((a:ℂ)*I)-
    (-(moment 1 (verticalGammaPoint g v))*((g:ℂ)*I))
  have ap : 0 < a := by unfold a; positivity
  have gp : 0 < g := by unfold g; positivity
  have d (v : ℝ) : HasDerivAt T (D v) v := (verticalMoment_derivative ap v).sub (verticalMoment_derivative gp v)
  have bd (v : ℝ) : ‖D v‖ ≤ 1 := by
    exact (norm_sub_le _ _).trans (by linarith only [norm_verticalMoment_derivative_le ap v,
      norm_verticalMoment_derivative_le gp v])
  have h : ‖T 1-T 0‖ ≤ 1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun v _ => (d v).hasDerivWithinAt) (fun v _ => bd v)
  have R : (T 1).re ≤ (T 0).re+1 := by
    have q := (re_le_norm (T 1-T 0)).trans h
    rw [sub_re] at q
    linarith
  let z := (b:ℂ)*((1+I)*(t:ℂ))
  have zp : 0 < z.re := by
    unfold z
    simpa [mul_re,add_re] using mul_pos hb ht
  have e₁ : (A:ℂ)*z = verticalGammaPoint a 1 := by
    unfold z verticalGammaPoint a
    push_cast
    ring
  have e₂ : (B:ℂ)*z = verticalGammaPoint g 1 := by
    unfold z verticalGammaPoint g
    push_cast
    ring
  have atZero (x : ℝ) : verticalGammaPoint x 0 = (x:ℂ) := by simp [verticalGammaPoint]
  have Z : (T 0).re = logGammaWeight (A*b) (B*b) t := by
    unfold T logGammaWeight
    rw [atZero,atZero,moment_ofReal,moment_ofReal,sub_re,ofReal_re,ofReal_re]
  unfold reflectionAmplitude
  change ‖scaleStirling A B z‖ ≤ _
  rw [scaleStirling_eq_exp_moments hA hB zp,e₁,e₂]
  change ‖Complex.exp (T 1)‖ ≤ _
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp ((T 0).re+1) := Real.exp_le_exp.mpr R
    _ = Real.exp 1*gammaWeight (A*b) (B*b) t := by rw [Z,Real.exp_add,gammaWeight,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le

end GLZ.PositivePhase
