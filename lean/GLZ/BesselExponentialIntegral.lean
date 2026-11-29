module

public import GLZ.BesselFrobenius
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The real modified Bessel integral in logarithmic coordinates. Its
differential equation and Gamma boundary values follow directly from
differentiation, reflection of the integration variable, and integration
by parts. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter MeasureTheory
open scoped Topology

noncomputable def besselExponentialDensity (s v u : ℝ) : ℝ :=
  Real.exp (s*u-Real.exp u-v*Real.exp (-u))

noncomputable def besselExponentialIntegral (s v : ℝ) : ℝ := ∫ u, besselExponentialDensity s v u

private theorem exp_pair_lower (u : ℝ) : 1+u^2/2 ≤ Real.exp u+Real.exp (-u) := by
  rcases le_total 0 u with p | p
  · linarith only [Real.quadratic_le_exp_of_nonneg p,Real.exp_pos (-u),p]
  · have h := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr p)
    rw [neg_sq] at h
    linarith only [h,Real.exp_pos u,p]

theorem besselExponentialDensity_integrable (s : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (besselExponentialDensity s v) := by
  let b := min (1:ℝ) v
  have bp : 0 < b := lt_min zero_lt_one hv
  let M (u : ℝ) := Real.exp (s^2/b)*Real.exp (-(b/4)*u^2)
  have iM : Integrable M := (integrable_exp_neg_mul_sq (by positivity : 0 < b/4)).const_mul _
  have c : Continuous (besselExponentialDensity s v) := by unfold besselExponentialDensity; fun_prop
  apply iM.mono' c.aestronglyMeasurable
  filter_upwards with u
  have e : b*(1+u^2/2) ≤ Real.exp u+v*Real.exp (-u) := calc
    _ ≤ b*(Real.exp u+Real.exp (-u)) := mul_le_mul_of_nonneg_left (exp_pair_lower u) bp.le
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (Real.exp_pos _).le (min_le_left _ _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)
  have C : s*u ≤ s^2/b+(b/4)*u^2 := by
    apply (mul_le_mul_iff_of_pos_right bp).mp
    have p : (s^2/b+(b/4)*u^2)*b = s^2+(b*u)^2/4 := by field_simp [bp.ne'] <;> ring
    rw [p]
    nlinarith only [sq_nonneg (s-b*u/2)]
  unfold M besselExponentialDensity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
  linarith only [C,e,bp]

set_option backward.isDefEq.respectTransparency false in
theorem besselExponentialIntegral_deriv (s : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (besselExponentialIntegral s) (-besselExponentialIntegral (s-1) v) v := by
  let S := Ioi (v/2)
  let F := besselExponentialDensity
  let G (w u : ℝ) := -F (s-1) w u
  have f (w : ℝ) : Continuous (F s w) := by unfold F besselExponentialDensity; fun_prop
  have g (w : ℝ) : Continuous (G w) := by unfold G F besselExponentialDensity; fun_prop
  have d (u w : ℝ) : HasDerivAt (fun y => F s y u) (G w u) w := by
    have X := (((hasDerivAt_id w).mul_const (Real.exp (-u))).const_sub (s*u-Real.exp u)).exp
    change HasDerivAt (fun y => F s y u) _ w at X
    convert X using 1
    unfold G F besselExponentialDensity
    rw [show (s-1)*u-Real.exp u-w*Real.exp (-u) = -u+(s*u-Real.exp u-w*Real.exp (-u)) by ring,
      Real.exp_add]
    simp only [id_eq,one_mul,zero_sub,neg_mul]
    ring
  have bound : ∀ᵐ u ∂volume, ∀ w ∈ S, ‖G w u‖ ≤ F (s-1) (v/2) u := by
    filter_upwards with u w hw
    unfold G F besselExponentialDensity S at *
    rw [norm_neg,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (show v/2 ≤ w from hw.le) (Real.exp_pos _).le) _
  have N : S ∈ 𝓝 v := Ioi_mem_nhds (half_lt_self hv)
  have gI : Integrable (F (s-1) (v/2)) := besselExponentialDensity_integrable _ (half_pos hv)
  have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le N
    (Eventually.of_forall fun w => (f w).aestronglyMeasurable)
    (besselExponentialDensity_integrable s hv) (g v).aestronglyMeasurable bound gI
    (Eventually.of_forall fun u w _ => d u w)).2
  change HasDerivAt (besselExponentialIntegral s) (∫ u, -F (s-1) v u) v at result
  rwa [integral_neg] at result

set_option backward.isDefEq.respectTransparency false in
theorem besselExponentialIntegral_equation (s : ℝ) :
    satisfiesBesselEquation s (besselExponentialIntegral s) (fun v => -besselExponentialIntegral (s-1) v) := by
  intro v hv
  refine ⟨besselExponentialIntegral_deriv s hv,?_⟩
  let F := besselExponentialDensity
  let G (u : ℝ) := (s-1)*F (s-1) v u-F s v u+v*F (s-2) v u
  have i (s' : ℝ) : Integrable (F s' v) := besselExponentialDensity_integrable s' hv
  have iG : Integrable G := (((i (s-1)).const_mul _).sub (i s)).add ((i (s-2)).const_mul _)
  have d (u : ℝ) : HasDerivAt (F (s-1) v) (G u) u := by
    have a := ((hasDerivAt_id u).const_mul (s-1)).sub (Real.hasDerivAt_exp u)
    have b := (((hasDerivAt_id u).neg).exp).const_mul v
    have D := (a.sub b).exp
    change HasDerivAt (F (s-1) v) _ u at D
    convert D using 1
    unfold G F besselExponentialDensity
    rw [show s*u-Real.exp u-v*Real.exp (-u) =
      ((s-1)*u-Real.exp u-v*Real.exp (-u))+u by ring,Real.exp_add,
      show (s-2)*u-Real.exp u-v*Real.exp (-u) =
      ((s-1)*u-Real.exp u-v*Real.exp (-u))+(-u) by ring,Real.exp_add]
    simp only [Pi.sub_apply,Pi.neg_apply,id_eq,mul_one,neg_one_mul]
    ring
  have e := integral_eq_zero_of_hasDerivAt_of_integrable d iG (i (s-1))
  let U (u : ℝ) := (s-1)*F (s-1) v u
  let V (u : ℝ) := v*F (s-2) v u
  have iU : Integrable U := (i (s-1)).const_mul _
  have iV : Integrable V := (i (s-2)).const_mul _
  have I : (∫ u, G u) = (s-1)*(∫ u, F (s-1) v u)-(∫ u, F s v u)+v*(∫ u, F (s-2) v u) := by
    change (∫ u, (U u-F s v u)+V u) = _
    rw [integral_add (f := fun u => U u-F s v u) (iU.sub (i s)) iV,integral_sub iU (i s)]
    unfold U V
    rw [integral_const_mul,integral_const_mul]
  rw [I] at e
  have eq : besselExponentialIntegral (s-2) v = ((s-1)*(-besselExponentialIntegral (s-1) v)+
      besselExponentialIntegral s v)/v := by
    apply (eq_div_iff hv.ne').mpr
    unfold besselExponentialIntegral
    linear_combination e
  rw [← eq]
  have dH := (besselExponentialIntegral_deriv (s-1) hv).neg
  rw [neg_neg,show s-1-1 = s-2 by ring] at dH
  change HasDerivAt (fun y => -besselExponentialIntegral (s-1) y)
    (besselExponentialIntegral (s-2) v) v at dH
  exact dH

private theorem besselDensity_gamma_subst (s u : ℝ) :
    besselExponentialDensity s 0 u = Real.exp u*(Real.exp (-Real.exp u)*(Real.exp u)^(s-1)) := by
  unfold besselExponentialDensity
  rw [zero_mul,sub_zero,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem besselExponentialIntegral_at_zero {s : ℝ} (hs : 0 < s) :
    Integrable (besselExponentialDensity s 0) ∧ besselExponentialIntegral s 0 = Real.Gamma s := by
  let f (y : ℝ) := Real.exp (-y)*y^(s-1)
  have e : besselExponentialDensity s 0 = fun u => Real.exp u • f (Real.exp u) :=
    funext fun u => besselDensity_gamma_subst s u
  unfold besselExponentialIntegral
  rw [e]
  exact ⟨(integrable_comp_exp f).mpr (Real.GammaIntegral_convergent hs),
    (integral_comp_exp f).trans (Real.Gamma_eq_integral hs).symm⟩

theorem besselExponentialIntegral_tendsto_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (besselExponentialIntegral s) (𝓝[>] 0) (𝓝 (Real.Gamma s)) := by
  rw [← (besselExponentialIntegral_at_zero hs).2]
  apply tendsto_integral_filter_of_dominated_convergence (besselExponentialDensity s 0)
  · exact Eventually.of_forall (fun v => (show Continuous (besselExponentialDensity s v) by
      unfold besselExponentialDensity; fun_prop).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    exact Eventually.of_forall fun u => by
      unfold besselExponentialDensity
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,zero_mul,sub_zero]
      exact sub_le_self _ (mul_nonneg hv.le (Real.exp_pos _).le)
  · exact (besselExponentialIntegral_at_zero hs).1
  · exact Eventually.of_forall fun u => (show Continuous (fun x => besselExponentialDensity s x u) by
      unfold besselExponentialDensity; fun_prop).continuousAt.continuousWithinAt

theorem besselExponentialIntegral_reflect (s : ℝ) {v : ℝ} (hv : 0 < v) :
    besselExponentialIntegral s v = v^s*besselExponentialIntegral (-s) v := by
  have e (u : ℝ) : besselExponentialDensity s v (Real.log v-u) = v^s*besselExponentialDensity (-s) v u := by
    have a : Real.exp (Real.log v-u) = v*Real.exp (-u) := by
      rw [Real.exp_sub,Real.exp_log hv,Real.exp_neg,div_eq_mul_inv]
    have b : v*Real.exp (-(Real.log v-u)) = Real.exp u := by
      rw [show -(Real.log v-u) = u-Real.log v by ring,Real.exp_sub,Real.exp_log hv]
      field_simp [hv.ne']
    unfold besselExponentialDensity
    rw [a,b,Real.rpow_def_of_pos hv,← Real.exp_add]
    congr 1
    ring
  unfold besselExponentialIntegral
  rw [← integral_const_mul]
  calc
    _ = ∫ u, besselExponentialDensity s v (Real.log v-u) := by
      conv_rhs => rw [← integral_neg_eq_self]
      simp only [sub_neg_eq_add,integral_add_left_eq_self]
    _ = _ := integral_congr_ae (Eventually.of_forall e)

theorem besselExponentialSlope_tendsto_zero {s : ℝ} (hs : s < 1) :
    Tendsto (fun v : ℝ => v^(1-s)*(-besselExponentialIntegral (s-1) v)) (𝓝[>] 0)
      (𝓝 (-Real.Gamma (1-s))) := by
  have h := (besselExponentialIntegral_tendsto_zero (sub_pos.mpr hs)).neg
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  rw [besselExponentialIntegral_reflect (s-1) hv,← mul_neg,
    ← mul_assoc,← Real.rpow_add hv,show 1-s+(s-1) = 0 by ring,Real.rpow_zero,one_mul]
  rw [show -(s-1) = 1-s by ring]

end GLZ.WaveNodes
