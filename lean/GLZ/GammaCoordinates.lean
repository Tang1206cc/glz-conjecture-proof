module

public import GLZ.ExteriorCoefficients
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-! Geometric mean and logarithmic ratio coordinates on the positive
quadrant. Two one-dimensional substitutions give the Jacobian (2q). -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Set MeasureTheory

private theorem square_image {x : ℝ} (hx : 0 < x) :
    (fun q : ℝ => q^2/x) '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨q,(hq : 0 < q),rfl⟩
    exact div_pos (pow_pos hq 2) hx
  · intro hy
    have hp : 0 < x*y := mul_pos hx hy
    use Real.sqrt (x*y), Real.sqrt_pos.mpr hp
    change (Real.sqrt (x*y))^2/x = y
    rw [Real.sq_sqrt hp.le]
    field_simp

private theorem square_inj {x : ℝ} (hx : 0 < x) :
    InjOn (fun q : ℝ => q^2/x) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) eq
  exact (sq_eq_sq₀ ha.le hb.le).mp ((div_left_inj₀ hx.ne').mp eq)

private theorem square_deriv (x q : ℝ) :
    HasDerivWithinAt (fun v : ℝ => v^2/x) (2*q/x) (Ioi 0) q := by
  apply HasDerivAt.hasDerivWithinAt
  convert (((hasDerivAt_id q).pow 2).div_const x) using 1 <;> norm_num [id]

private theorem exp_image {q : ℝ} (hq : 0 < q) :
    (fun u : ℝ => q*Real.exp u) '' (univ : Set ℝ) = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    exact mul_pos hq (Real.exp_pos _)
  · intro hx
    have hp : 0 < x/q := div_pos hx hq
    use Real.log (x/q), mem_univ _
    change q*Real.exp (Real.log (x/q)) = x
    rw [Real.exp_log hp,mul_div_cancel₀ _ hq.ne']

private theorem exp_inj {q : ℝ} (hq : 0 < q) :
    InjOn (fun u : ℝ => q*Real.exp u) (univ : Set ℝ) :=
  ((mul_right_injective₀ hq.ne').comp Real.exp_injective).injOn

private theorem exp_deriv (q u : ℝ) :
    HasDerivWithinAt (fun v : ℝ => q*Real.exp v) (q*Real.exp u) (univ : Set ℝ) u :=
  ((Real.hasDerivAt_exp u).const_mul q).hasDerivWithinAt

private noncomputable def squarePullback (F : ℝ×ℝ → ℂ) (p : ℝ×ℝ) : ℂ :=
  (2*p.2/p.1) • F (p.1,p.2^2/p.1)

noncomputable def logRatioPullback (F : ℝ×ℝ → ℂ) (p : ℝ×ℝ) : ℂ :=
  (2*p.1) • F (p.1*Real.exp p.2,p.1*Real.exp (-p.2))

private theorem squarePullback_slice (F : ℝ×ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y => F (x,y)) positiveVolume ↔
      Integrable (fun q => squarePullback F (x,q)) positiveVolume := by
  have e := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun q _ => square_deriv x q) (square_inj hx) (fun y => F (x,y))
  rw [square_image hx] at e
  refine e.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with q (hq : 0 < q)
  simp only [squarePullback,abs_of_pos (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hq) hx)]

private theorem squarePullback_integral (F : ℝ×ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ y, F (x,y) ∂positiveVolume) = ∫ q, squarePullback F (x,q) ∂positiveVolume := by
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun q _ => square_deriv x q) (square_inj hx) (fun y => F (x,y))
  rw [square_image hx] at e
  refine e.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with q (hq : 0 < q)
  simp only [squarePullback,abs_of_pos (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hq) hx)]

private theorem squarePullback_norm_integral (F : ℝ×ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ y, ‖F (x,y)‖ ∂positiveVolume) = ∫ q, ‖squarePullback F (x,q)‖ ∂positiveVolume := by
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun q _ => square_deriv x q) (square_inj hx) (fun y => ‖F (x,y)‖)
  rw [square_image hx] at e
  refine e.trans (integral_congr_ae ?_)
  filter_upwards with q
  simp only [squarePullback,norm_smul,Real.norm_eq_abs,smul_eq_mul]

private theorem exp_subst_point (F : ℝ×ℝ → ℂ) {q : ℝ} (hq : 0 < q) (u : ℝ) :
    |q*Real.exp u| • squarePullback F (q*Real.exp u,q) = logRatioPullback F (q,u) := by
  have hp : 0 < q*Real.exp u := mul_pos hq (Real.exp_pos _)
  have t : q^2/(q*Real.exp u) = q*Real.exp (-u) := by
    rw [Real.exp_neg]
    field_simp
  have c : q*Real.exp u*(2*q/(q*Real.exp u)) = 2*q := by
    field_simp
  rw [squarePullback,logRatioPullback,abs_of_pos hp,smul_smul,c,t]

private theorem exp_subst_slice (F : ℝ×ℝ → ℂ) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => squarePullback F (x,q)) positiveVolume ↔
      Integrable (fun u => logRatioPullback F (q,u)) := by
  have e := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => exp_deriv q u) (exp_inj hq) (fun x => squarePullback F (x,q))
  rwa [exp_image hq,integrableOn_univ,
    show (fun u => |q*Real.exp u| • squarePullback F (q*Real.exp u,q)) =
      (fun u => logRatioPullback F (q,u)) from funext (exp_subst_point F hq)] at e

private theorem exp_subst_integral (F : ℝ×ℝ → ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ x, squarePullback F (x,q) ∂positiveVolume) = ∫ u, logRatioPullback F (q,u) := by
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => exp_deriv q u) (exp_inj hq) (fun x => squarePullback F (x,q))
  rwa [exp_image hq,setIntegral_univ,
    show (fun u => |q*Real.exp u| • squarePullback F (q*Real.exp u,q)) =
      (fun u => logRatioPullback F (q,u)) from funext (exp_subst_point F hq)] at e

private theorem exp_subst_norm_integral (F : ℝ×ℝ → ℂ) {q : ℝ} (hq : 0 < q) :
    (∫ x, ‖squarePullback F (x,q)‖ ∂positiveVolume) = ∫ u, ‖logRatioPullback F (q,u)‖ := by
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => exp_deriv q u) (exp_inj hq) (fun x => ‖squarePullback F (x,q)‖)
  rw [exp_image hq,setIntegral_univ] at e
  apply e.trans
  apply integral_congr_ae
  filter_upwards with u
  rw [← exp_subst_point F hq u,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul]

theorem gamma_logRatio_integral {F : ℝ×ℝ → ℂ} (hM : Measurable F)
    (hF : Integrable F (positiveVolume.prod positiveVolume)) :
    Integrable (logRatioPullback F) (positiveVolume.prod volume) ∧
      (∫ p, F p ∂positiveVolume.prod positiveVolume) =
        ∫ u : ℝ, ∫ q, logRatioPullback F (q,u) ∂positiveVolume := by
  let G := squarePullback F
  let K := logRatioPullback F
  have pos : ∀ᵐ x ∂positiveVolume, 0 < x :=
    ae_restrict_mem measurableSet_Ioi
  have GM : Measurable G := by
    unfold G squarePullback
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => 2*p.2/p.1)).smul
      (hM.comp (by fun_prop))
  have KM : Measurable K := by
    unfold K logRatioPullback
    exact (by fun_prop : Measurable (fun p : ℝ×ℝ => 2*p.1)).smul
      (hM.comp (by fun_prop))
  have GI : Integrable G (positiveVolume.prod positiveVolume) := by
    refine (integrable_prod_iff GM.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [pos,hF.prod_right_ae] with x hx h
      exact (squarePullback_slice F hx).mp h
    · apply hF.integral_norm_prod_left.congr
      exact pos.mono fun x hx => squarePullback_norm_integral F hx
  have KI : Integrable K (positiveVolume.prod volume) := by
    refine (integrable_prod_iff KM.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [pos,GI.prod_left_ae] with q hq h
      exact (exp_subst_slice F hq).mp h
    · apply GI.swap.integral_norm_prod_left.congr
      exact pos.mono fun q hq => exp_subst_norm_integral F hq
  refine ⟨KI,?_⟩
  calc
    _ = ∫ x, ∫ y, F (x,y) ∂positiveVolume ∂positiveVolume := integral_prod _ hF
    _ = ∫ x, ∫ q, G (x,q) ∂positiveVolume ∂positiveVolume :=
      integral_congr_ae (pos.mono fun x hx => squarePullback_integral F hx)
    _ = ∫ q, ∫ x, G (x,q) ∂positiveVolume ∂positiveVolume := integral_integral_swap GI
    _ = ∫ q, (∫ u : ℝ, K (q,u)) ∂positiveVolume :=
      integral_congr_ae (pos.mono fun q hq => exp_subst_integral F hq)
    _ = _ := integral_integral_swap KI

end GLZ.ExteriorGamma
