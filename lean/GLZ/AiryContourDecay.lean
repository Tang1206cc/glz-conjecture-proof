module

public import GLZ.PositiveBrokenContour
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! On the sloping part of the turning-point contour the hyperbolic
action and its cubic approximation both have Gaussian damping. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

private theorem sinh_mul_cos_le_cubic {v : ℝ} (hv : v ∈ Icc (0:ℝ) (Real.pi/2)) :
    Real.sinh v*Real.cos v ≤ v-v^3/6 := by
  let f (x : ℝ) := x-x^3/6-Real.sinh x*Real.cos x
  let q (x : ℝ) := 1-x^2/2-(Real.cosh x*Real.cos x-Real.sinh x*Real.sin x)
  have df (x : ℝ) : HasDerivAt f (q x) x := by
    have h := hasDerivAt_id x
    have D := (h.sub ((h.pow 3).div_const 6)).sub ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cos x))
    change HasDerivAt f _ x at D
    convert D using 1
    simp only [q,id_eq,mul_one]
    ring
  have dq (x : ℝ) : HasDerivAt q (2*Real.cosh x*Real.sin x-x) x := by
    have h := hasDerivAt_id x
    have D := (((h.pow 2).div_const 2).const_sub 1).sub
      (((Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cos x)).sub
        ((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_sin x)))
    change HasDerivAt q _ x at D
    convert D using 1
    simp only [id_eq,mul_one]
    ring
  have nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
      0 ≤ 2*Real.cosh x*Real.sin x-x := by
    have k : (1/2:ℝ) ≤ 2/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
    have s := (mul_le_mul_of_nonneg_right k hx.1).trans (Real.mul_le_sin hx.1 hx.2)
    have sp : 0 ≤ Real.sin x := (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hx.1).trans s
    have h := le_mul_of_one_le_left sp (Real.one_le_cosh x)
    linarith only [s,h]
  have qM : MonotoneOn q (Icc (0:ℝ) (Real.pi/2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (dq x).continuousAt.continuousWithinAt)
      (fun x _ => (dq x).hasDerivWithinAt) (fun _ hx => nonneg (interior_subset hx))
  have hz : (0:ℝ) ∈ Icc (0:ℝ) (Real.pi/2) := ⟨le_rfl,Real.pi_div_two_pos.le⟩
  have q₀ : q 0 = 0 := by norm_num [q]
  have fM : MonotoneOn f (Icc (0:ℝ) (Real.pi/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (df x).continuousAt.continuousWithinAt)
      (fun x _ => (df x).hasDerivWithinAt)
    intro x hx
    have hx' := interior_subset hx
    simpa only [q₀] using qM hz hx' hx'.1
  have ha := fM hz hv hv.1
  have f₀ : f 0 = 0 := by norm_num [f]
  rw [f₀] at ha
  exact sub_nonneg.mp ha

theorem shifted_slant_damping {A B b β v : ℝ}
    (hb : 0 ≤ β) (hv : 0 ≤ v) (hδ : β+v ≤ Real.pi/2)
    (hν : reflectionNu A B b = Real.cos β) :
    reflectionClock A B b+(reflectionNu A B b)*v^3/3+(4/Real.pi)*Real.sin β*v^2 ≤
      (complexReflectionPhase A B b (shiftedPoint v (β+v))).im := by
  have Hβ : β ≤ Real.pi/2 := by linarith only [hδ,hv]
  have c : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],Hβ⟩
  have s : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb (Hβ.trans (half_le_self Real.pi_pos.le))
  have h := sinh_mul_cos_le_cubic ⟨hv,by linarith only [hδ,hb]⟩
  have S₁ := mul_le_mul_of_nonneg_left h c
  have sv := Real.mul_le_sin hv (show v ≤ Real.pi/2 by linarith only [hδ,hb])
  have svp : 0 ≤ Real.sin v := (mul_nonneg (by positivity : 0 ≤ 2/Real.pi) hv).trans sv
  have S₂ : (2/Real.pi)*v^2 ≤ Real.sinh v*Real.sin v := calc
    _ = v*((2/Real.pi)*v) := by ring
    _ ≤ v*Real.sin v := mul_le_mul_of_nonneg_left sv hv
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.self_le_sinh_iff.mpr hv) svp
  have S₃ := mul_le_mul_of_nonneg_left S₂ s
  unfold shiftedPoint
  rw [(reflectionPhase_parts A B b v (β+v)).2,hν,Real.cos_add]
  linarith only [S₁,S₃,show (4/Real.pi)*Real.sin β*v^2 =
    2*(Real.sin β*((2/Real.pi)*v^2)) by ring,
    show Real.sinh v*(Real.cos β*Real.cos v-Real.sin β*Real.sin v) =
      Real.cos β*(Real.sinh v*Real.cos v)-Real.sin β*(Real.sinh v*Real.sin v) by ring,
    show Real.cos β*(v-v^3/6) = Real.cos β*v-Real.cos β*v^3/6 by ring]

theorem reflection_shift_real_lower {A B b v δ : ℝ} (hb : 0 ≤ b) (hAB : B ≤ A)
    (hν : 0 ≤ reflectionNu A B b) (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) :
    Real.pi*reflectionNu A B b ≤
      (complexReflectionPhase A B b (shiftedPoint v δ)+(reflectionShift A b:ℂ)).re := by
  have sp : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ.1 (hδ.2.trans (half_le_self Real.pi_pos.le))
  have P := mul_nonneg (zero_le_one.trans (Real.one_le_cosh v)) sp
  have q := mul_le_mul_of_nonneg_left hδ.2 hν
  have E : 2*Real.pi*reflectionNu A B b ≤ reflectionShift A b := by
    unfold reflectionNu reflectionShift
    have H := mul_le_mul_of_nonneg_left hAB (mul_nonneg Real.pi_pos.le hb)
    linarith only [H]
  unfold shiftedPoint
  rw [add_re,ofReal_re,(reflectionPhase_parts A B b v δ).1]
  linarith only [P,q,E]

theorem cubic_slant_real (μ B s : ℝ) :
    let z : ℂ := (s:ℂ)+((B+s:ℝ):ℂ)*I
    ((z^3)/3+(μ:ℂ)*z).re = (μ-B^2)*s-2*B*s^2-(2/3)*s^3 := by
  dsimp only
  rw [show (3:ℕ) = 2+1 by decide,pow_succ,pow_two,div_eq_mul_inv]
  simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,
    mul_one,add_zero,zero_add,show ((3:ℂ)⁻¹).re = 1/3 by norm_num,show ((3:ℂ)⁻¹).im = 0 by norm_num]
  ring

end GLZ.PositivePhase
