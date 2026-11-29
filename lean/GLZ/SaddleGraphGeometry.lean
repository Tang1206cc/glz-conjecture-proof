module

public import GLZ.SaddleParameter
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! At each nonzero real coordinate, the contour where the imaginary
part is constant lies beyond the saddle in the real projection. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def saddleSeam (β v : ℝ) : ℝ :=
  Real.arccos (Real.cos β*|v|/Real.sinh |v|)

theorem saddleSeam_spec {β v : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    let δ := saddleSeam β v
    β < δ ∧ δ < Real.pi/2 ∧ Real.cos δ = Real.cos β*v/Real.sinh v := by
  let n := Real.cos β
  let u := Real.cos β*|v|/Real.sinh |v|
  let δ := saddleSeam β v
  have np : 0 < n := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1,Real.pi_pos],hβ.2⟩
  have vp : 0 < |v| := abs_pos.mpr hv
  have sp : 0 < Real.sinh |v| := Real.sinh_pos_iff.mpr vp
  have us : u < n := by
    apply (div_lt_iff₀ sp).mpr
    exact mul_lt_mul_of_pos_left (Real.self_lt_sinh_iff.mpr vp) np
  have up : 0 < u := div_pos (mul_pos np vp) sp
  have U : u ≤ 1 := us.le.trans (Real.cos_le_one β)
  have eu : Real.cos δ = u := Real.cos_arccos (by linarith only [up]) U
  have dp : δ < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr up
  have d₀ : 0 ≤ δ := Real.arccos_nonneg u
  have b : β < δ := by
    by_contra! h
    have M := Real.cos_le_cos_of_nonneg_of_le_pi d₀
      (by linarith only [hβ.2,Real.pi_pos] : β ≤ Real.pi) h
    rw [eu] at M
    exact (not_le_of_gt us) M
  refine ⟨b,dp,eu.trans ?_⟩
  rcases lt_or_gt_of_ne hv with h | h
  · unfold u
    rw [abs_of_neg h,Real.sinh_neg,mul_neg,neg_div_neg_eq]
  · simp only [u,abs_of_pos h]

private theorem sinh_lt_mul_cosh {v : ℝ} (hv : 0 < v) : Real.sinh v < v*Real.cosh v := by
  let f (x : ℝ) := x*Real.cosh x-Real.sinh x
  have d (x : ℝ) : HasDerivAt f (x*Real.sinh x) x := by
    have H := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    change HasDerivAt f _ x at H
    simpa only [id_eq,one_mul,add_sub_cancel_left] using H
  have mono : StrictMonoOn f (Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (d x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(d x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have e : f 0 = 0 := by simp [f]
  have g := mono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show v ∈ Ici 0 from hv.le) hv
  rw [e] at g
  exact sub_pos.mp g

theorem saddleSeam_cos_bound {β v : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    Real.cos β < Real.cosh v*Real.cos (saddleSeam β v) := by
  have np : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1,Real.pi_pos],hβ.2⟩
  have p : 0 < |v| := abs_pos.mpr hv
  have e : v/Real.sinh v = |v|/Real.sinh |v| := by
    rcases lt_or_gt_of_ne hv with h | h
    · rw [abs_of_neg h,Real.sinh_neg,neg_div_neg_eq]
    · rw [abs_of_pos h]
  rw [(saddleSeam_spec hβ hv).2.2,mul_div_assoc,e,← Real.cosh_abs v]
  rw [show Real.cosh |v| * (Real.cos β*(|v| / Real.sinh |v|)) =
    (Real.cos β*(|v| * Real.cosh |v|))/Real.sinh |v| by ring]
  apply (lt_div_iff₀ (Real.sinh_pos_iff.mpr p)).mpr
  exact (mul_lt_mul_of_pos_left (sinh_lt_mul_cosh p) np).trans_eq (by ring)

theorem saddleSeam_clock {W β v : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    let z := (v:ℂ)+((saddleSeam β v:ℝ):ℂ)*I
    (saddleParameter W (Real.cos β) z).im = W := by
  dsimp only
  rw [(saddleParameter_parts W (Real.cos β) v (saddleSeam β v)).2,(saddleSeam_spec hβ hv).2.2]
  have sn : Real.sinh v ≠ 0 := fun h =>
    hv (Real.sinh_injective (h.trans Real.sinh_zero.symm))
  field_simp [sn]
  ring

theorem saddleSeam_real_gt {W β v : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    let z := (v:ℂ)+((saddleSeam β v:ℝ):ℂ)*I
    realPart β < (saddleParameter W (Real.cos β) z).re := by
  let δ := saddleSeam β v
  let n := Real.cos β
  let f (u : ℝ) := 2*(Real.cosh v*Real.sin u-n*u)
  obtain ⟨βδ,δU,h⟩ := saddleSeam_spec hβ hv
  have C : n < Real.cosh v*Real.cos δ := saddleSeam_cos_bound hβ hv
  have d (u : ℝ) : HasDerivAt f (2*(Real.cosh v*Real.cos u-n)) u := by
    have Q := (((Real.hasDerivAt_sin u).const_mul (Real.cosh v)).sub
      ((hasDerivAt_id u).const_mul n)).const_mul 2
    convert Q using 1
    · funext x
      simp only [f,Pi.sub_apply,id_eq]
    · simp only [mul_one]
  have mono : StrictMonoOn f (Icc β δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc β δ) (fun u _ => (d u).continuousAt.continuousWithinAt)
    intro u hu
    have h := (show u ∈ Icc β δ from interior_subset hu)
    have a := Real.cos_le_cos_of_nonneg_of_le_pi (hβ.1.le.trans h.1)
      (by linarith only [δU,Real.pi_pos] : δ ≤ Real.pi) h.2
    rw [(d u).deriv]
    have p := C.trans_le (mul_le_mul_of_nonneg_left a (Real.cosh_pos v).le)
    linarith only [p]
  have q := mono (left_mem_Icc.mpr βδ.le) (right_mem_Icc.mpr βδ.le) βδ
  have s : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have r : realPart β < f β := by
    unfold realPart f n
    have p := mul_lt_mul_of_pos_right (Real.one_lt_cosh.mpr hv) s
    linarith only [p]
  dsimp only
  rw [(saddleParameter_parts W (Real.cos β) v (saddleSeam β v)).1]
  exact r.trans q

end GLZ.PositivePhase
