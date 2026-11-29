module

public import GLZ.BarnesSaddleIntegral
public import GLZ.RationalExpHorner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A real convex lower bound controls both tails of the Barnes saddle
uniformly as the spectral parameter varies. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set GLZ.RationalIntervals

noncomputable def barnesNormalizedAction (b u : ℝ) : ℝ :=
  Real.cosh u-1+b*(Real.sinh u-u)

theorem barnesAction_eq_normalized (B : ℝ) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    barnesAction B Y u =
      barnesCurvature B Y*barnesNormalizedAction (B/barnesCurvature B Y) u := by
  have p : 0 < barnesCurvature B Y := by unfold barnesCurvature; positivity
  unfold barnesAction barnesNormalizedAction
  field_simp [p.ne'] <;> ring

theorem barnesNormalizedAction_leading {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (u : ℝ) :
    Real.exp (-|u|)-1+|u| ≤ barnesNormalizedAction b u := by
  let P (x : ℝ) := Real.exp x-1-x
  have M (x : ℝ) (hx : 0 ≤ x) : P (-x) ≤ P x := by
    dsimp only [P]
    have h : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx
    rw [Real.sinh_eq] at h
    linarith only [h]
  have L : P (-|u|) ≤ P u ∧ P (-|u|) ≤ P (-u) := by
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
      exact ⟨M u h,le_rfl⟩
    · rw [abs_of_neg h,neg_neg]
      simpa only [neg_neg] using And.intro (le_refl (P u)) (M (-u) (neg_nonneg.mpr h.le))
  have A : barnesNormalizedAction b u = ((1+b)/2)*P u+((1-b)/2)*P (-u) := by
    unfold barnesNormalizedAction P
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  rw [A]
  have C : P (-|u|) = ((1+b)/2)*P (-|u|)+((1-b)/2)*P (-|u|) := by ring
  calc
    _ = P (-|u|) := by unfold P; ring
    _ ≤ _ := C ▸ add_le_add (mul_le_mul_of_nonneg_left L.1 (by linarith only [hb.1]))
      (mul_le_mul_of_nonneg_left L.2 (by linarith only [hb.2]))

private theorem exp_neg_cubic_lower {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6 ≤ Real.exp (-x) := by
  let U (v : ℝ) := Real.exp (-v)-1+v
  let V (v : ℝ) := -Real.exp (-v)+1-v+v^2/2
  let W (v : ℝ) := Real.exp (-v)-1+v-v^2/2+v^3/6
  have dV (v : ℝ) : HasDerivAt V (U v) v := by
    have E := (hasDerivAt_id v).neg.exp.neg
    have H := ((E.add_const 1).sub (hasDerivAt_id v)).add (((hasDerivAt_id v).pow 2).div_const 2)
    change HasDerivAt V _ v at H
    convert H using 1
    simp only [U,Pi.neg_apply,id_eq,mul_neg,mul_one,neg_neg,show (2-1:ℕ) = 1 by decide,pow_one,
      Nat.cast_ofNat]
    ring
  have dW (v : ℝ) : HasDerivAt W (V v) v := by
    have E := (hasDerivAt_id v).neg.exp
    have H := (((E.sub_const 1).add (hasDerivAt_id v)).sub
      (((hasDerivAt_id v).pow 2).div_const 2)).add (((hasDerivAt_id v).pow 3).div_const 6)
    change HasDerivAt W _ v at H
    convert H using 1
    simp only [V,Pi.neg_apply,id_eq,mul_neg,mul_one,show (2-1:ℕ) = 1 by decide,show (3-1:ℕ) = 2 by decide,
      pow_one,Nat.cast_ofNat]
    ring
  have Up (v : ℝ) : 0 ≤ U v := by
    have b := Real.add_one_le_exp (-v)
    unfold U
    linarith only [b]
  have vMono : Monotone V :=
    monotone_of_deriv_nonneg (fun v => (dV v).differentiableAt) (fun v => by rw [(dV v).deriv]; exact Up v)
  have Vp (v : ℝ) (h : 0 ≤ v) : 0 ≤ V v := by
    simpa only [V,neg_zero,Real.exp_zero,neg_add_cancel,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,add_zero] using vMono h
  have wMono : MonotoneOn W (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun v _ => (dW v).continuousAt.continuousWithinAt)
      (fun v _ => (dW v).differentiableAt.differentiableWithinAt)
    intro v hv
    rw [(dW v).deriv]
    exact Vp v (interior_subset hv)
  have b := wMono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  have w₀ : W 0 = 0 := by simp [W]
  rw [w₀] at b
  unfold W at b
  linarith only [b]

theorem barnesNormalizedAction_quadratic {b u : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hu : |u| ≤ 1/2) :
    (5/12)*u^2 ≤ barnesNormalizedAction b u := by
  have h := exp_neg_cubic_lower (abs_nonneg u)
  have e : |u|^3 ≤ (1/2)*u^2 := by
    rw [pow_succ,← abs_pow,abs_of_nonneg (sq_nonneg u),mul_comm]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have q := barnesNormalizedAction_leading hb u
  rw [sq_abs] at h
  linarith only [h,e,q]

private theorem exp_neg_half_bounds : (60/100:ℝ) ≤ Real.exp (-(1/2)) ∧
    Real.exp (-(1/2)) ≤ 61/100 := by
  obtain ⟨L,U⟩ := expHornerBound_contains (q := -(1/2)) (by decide +kernel)
  have A : (60/100:ℚ) ≤ (expHornerBound (-(1/2))).lower := by decide +kernel
  have B : (expHornerBound (-(1/2))).upper ≤ (61/100:ℚ) := by decide +kernel
  have A' := (Rat.cast_le (K := ℝ)).mpr A
  have B' := (Rat.cast_le (K := ℝ)).mpr B
  push_cast at A' B' L U
  exact ⟨A'.trans L,U.trans B'⟩

theorem barnesNormalizedAction_linear {b u : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hu : 1/2 ≤ |u|) :
    1/10+(39/100)*(|u|-1/2) ≤ barnesNormalizedAction b u := by
  let q := |u|-1/2
  let E := Real.exp (-(1/2:ℝ))
  have qp : 0 ≤ q := sub_nonneg.mpr hu
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q)) (Real.exp_pos (-(1/2:ℝ))).le
  rw [← Real.exp_add,show -(1/2:ℝ)+ -q = -|u| by unfold q; ring] at h
  change E*(-q+1) ≤ Real.exp (-|u|) at h
  obtain ⟨l,U⟩ := exp_neg_half_bounds
  have M := mul_le_mul_of_nonneg_right U qp
  have B := barnesNormalizedAction_leading hb u
  change E ≤ _ at U
  change _ ≤ E at l
  change E*q ≤ _ at M
  unfold q at h M
  linarith only [M,h,B,l]

end GLZ.WaveNodes
