module

public import GLZ.BarnesActionBounds
public import GLZ.AiryContourError
public import GLZ.SaddleHyperbolicBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Compare the real Barnes action with its quadratic part on the
central interval and with a linear envelope on the two tails. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory

private theorem abs_sinh_one_sub {u : ℝ} (hu : |u| ≤ 1/2) :
    |Real.sinh u-u| ≤ (1/5)*|u|^3 := by
  have H : ‖(u:ℂ)‖ ≤ 8/5 := by rw [norm_real,Real.norm_eq_abs]; linarith only [hu]
  have Q := PositivePhase.norm_sinh_sub_id_saddle H
  simpa only [← ofReal_sinh,← ofReal_sub,norm_real,Real.norm_eq_abs] using Q

private theorem abs_cosh_quadratic_sub {u : ℝ} (hu : |u| ≤ 1/2) :
    |Real.cosh u-1-u^2/2| ≤ (1/20)*|u|^4 := by
  let x := |u|
  let f (t : ℝ) := Real.cosh t-1-t^2/2
  let g (t : ℝ) := Real.sinh t-t
  have xp : 0 ≤ x := abs_nonneg _
  have d (t : ℝ) : HasDerivAt f (g t) t := by
    have h := ((Real.hasDerivAt_cosh t).sub_const 1).sub (((hasDerivAt_id t).pow 2).div_const 2)
    change HasDerivAt f _ t at h
    convert h using 1
    norm_num [g,id]
  have c : Continuous g := by unfold g; fun_prop
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable 0 x)
  have f₀ : f 0 = 0 := by norm_num [f]
  rw [f₀,sub_zero] at E
  have G : Continuous (fun t : ℝ => (1/5:ℝ)*t^3) := by fun_prop
  have M : (∫ t in (0:ℝ)..x, ‖g t‖) ≤ ∫ t in (0:ℝ)..x, (1/5:ℝ)*t^3 := by
    apply intervalIntegral.integral_mono_on xp (c.norm.intervalIntegrable 0 x) (G.intervalIntegrable 0 x)
    intro t ht
    have p : 0 ≤ t := ht.1
    have b : |t| ≤ 1/2 := (abs_of_nonneg p).trans_le (ht.2.trans hu)
    simpa only [g,Real.norm_eq_abs,abs_of_nonneg p] using abs_sinh_one_sub b
  have I : (∫ t in (0:ℝ)..x, (1/5:ℝ)*t^3) = (1/20)*x^4 := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have F : f x = Real.cosh u-1-u^2/2 := by
    have A : Real.cosh |u| = Real.cosh u := by
      rcases le_or_gt 0 u with p | p
      · rw [abs_of_nonneg p]
      · rw [abs_of_neg p,Real.cosh_neg]
    simp only [f,x,A,sq_abs]
  rw [← F,← E,← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm xp).trans (M.trans_eq I)

theorem abs_barnesNormalizedAction_sub_quadratic {b u : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hu : |u| ≤ 1/2) :
    |barnesNormalizedAction b u-u^2/2| ≤ (9/40)*|u|^3 := by
  have E := abs_cosh_quadratic_sub hu
  have O := abs_sinh_one_sub hu
  have F : |u|^4 ≤ (1/2)*|u|^3 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg _) _)
  rw [show barnesNormalizedAction b u-u^2/2 =
    (Real.cosh u-1-u^2/2)+b*(Real.sinh u-u) by unfold barnesNormalizedAction; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hb.1]
  have K := mul_le_of_le_one_left (abs_nonneg (Real.sinh u-u)) hb.2
  linarith only [K,O,E,F]

theorem norm_barnesNormalized_exp_sub_quadratic {b u : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hu : |u| ≤ 1/2)
    {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w*(barnesNormalizedAction b u:ℂ))-Complex.exp (-w*((u^2/2:ℝ):ℂ))‖ ≤
      (9/40)*‖w‖*|u|^3*Real.exp (-(5/12)*w.re*u^2) := by
  let Q := (u^2/2:ℝ)
  let F := barnesNormalizedAction b u
  let M := -(5/12)*w.re*u^2
  have p (v : ℝ) (h : (5/12)*u^2 ≤ v) : (-w*(v:ℂ)).re ≤ M := by
    rw [mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    have L := mul_le_mul_of_nonneg_left h hw
    unfold M
    nlinarith only [L]
  have hQ : (5/12)*u^2 ≤ Q := by unfold Q; nlinarith only [sq_nonneg u]
  have hF : (5/12)*u^2 ≤ F := barnesNormalizedAction_quadratic hb hu
  have K := PositivePhase.norm_exp_sub_exp_le (p F hF) (p Q hQ)
  apply K.trans
  rw [← mul_sub,← ofReal_sub,norm_mul,norm_neg,norm_real,Real.norm_eq_abs]
  have H : |F-Q| ≤ (9/40)*|u|^3 := abs_barnesNormalizedAction_sub_quadratic hb hu
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (norm_nonneg w)) (Real.exp_pos M).le).trans_eq
    (by unfold M; ring)

theorem norm_barnesNormalized_exp_sub_quadratic_tail {b u : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hu : 1/2 ≤ |u|) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w*(barnesNormalizedAction b u:ℂ))-Complex.exp (-w*((u^2/2:ℝ):ℂ))‖ ≤
      2*Real.exp (-w.re*(1/10+(39/100)*(|u|-1/2))) := by
  let M := 1/10+(39/100)*(|u|-1/2)
  have p (v : ℝ) (h : M ≤ v) : ‖Complex.exp (-w*(v:ℂ))‖ ≤ Real.exp (-w.re*M) := by
    rw [norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hw)
  have hF : M ≤ barnesNormalizedAction b u := barnesNormalizedAction_linear hb hu
  have hQ : M ≤ u^2/2 := by
    unfold M
    have h : (1/2)*(|u|-1/2)+1/8 ≤ u^2/2 := by nlinarith only [sq_nonneg (|u|-1/2),sq_abs u]
    linarith only [h,hu]
  exact (norm_sub_le _ _).trans ((add_le_add (p _ hF) (p _ hQ)).trans_eq (by unfold M; ring))

end GLZ.WaveNodes
