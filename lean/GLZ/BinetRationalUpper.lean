module

public import GLZ.BinetPeriodicLaplace
public import GLZ.Binet
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The periodic Binet representation is holomorphic on the upper
half-plane. Its sign in the upper-right quadrant follows from the
pointwise sign of the rational kernel. -/

@[expose] public section

namespace GLZ.Binet

open Complex MeasureTheory Set Metric Filter
open scoped Topology

private theorem norm_sub_im_le (w z : ℂ) : |w.im-z.im| ≤ ‖w-z‖ := by
  simpa only [sub_im] using abs_im_le_norm (w-z)

private theorem reciprocal_tail_integrable {j : ℕ} (hj : 2 ≤ j) :
    IntegrableOn (fun x : ℝ => ((1+x)^j)⁻¹) (Ioi 0) := by
  let f (x : ℝ) := ((1+x)^j)⁻¹
  have M : Measurable f := by unfold f; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · have I : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) 1) :=
      continuous_const.continuousOn.integrableOn_Icc
    apply (I.mono_set Ioc_subset_Icc_self).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) (μ := volume) measurableSet_Ioc] with x hx
    have h : 1 ≤ 1+x := by linarith only [hx.1]
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h j
  · have hp : -(j:ℝ) < -1 := by
      have p : (2:ℝ) ≤ j := by exact_mod_cast hj
      linarith only [p]
    apply (integrableOn_Ioi_rpow_of_lt hp (by norm_num : (0:ℝ) < 1)).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (s := Ioi (1:ℝ)) (μ := volume) measurableSet_Ioi] with x hx
    have p : 0 < x := zero_lt_one.trans hx
    unfold f
    rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg p.le,Real.rpow_natCast]
    exact (inv_le_inv₀ (pow_pos (by positivity) _) (pow_pos p _)).mpr
      (pow_le_pow_left₀ p.le (by linarith) j)

theorem rationalBinet_near_majorant {z : ℂ} (hz : 0 < z.im) {j : ℕ} (hj : 2 ≤ j) :
    ∃ d > 0, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      (∀ w ∈ ball z (2*d), 0 < w.im) ∧
      ∀ x ∈ Ioi (0:ℝ), ∀ w ∈ ball z (2*d),
        ‖(periodicWeight x:ℂ)/(w+(x:ℂ))^j‖ ≤ B x := by
  let ε := z.im/2
  let d := min 1 (ε/2)
  let R := ‖z‖+2
  let K := 1+(1+R)/ε
  let B (x : ℝ) := ((1/8)*K^j)*((1+x)^j)⁻¹
  have ep : 0 < ε := half_pos hz
  have dp : 0 < d := lt_min zero_lt_one (half_pos ep)
  have rp : 0 < R := by unfold R; positivity
  have kp : 0 < K := by unfold K; positivity
  have hd : 2*d ≤ ε := by unfold d; linarith only [min_le_right (1:ℝ) (ε/2)]
  have near (w : ℂ) (hw : w ∈ ball z (2*d)) : ε ≤ w.im ∧ ‖w‖ ≤ R := by
    have p := mem_ball.mp hw
    rw [dist_eq_norm] at p
    have e := (norm_sub_im_le w z).trans p.le
    have h := (abs_le.mp e).1
    have q : 2*d ≤ 2 := by unfold d; linarith only [min_le_left (1:ℝ) (ε/2)]
    refine ⟨by unfold ε at hd ⊢; linarith only [h,hd],?_⟩
    have S := norm_add_le (w-z) z
    rw [sub_add_cancel] at S
    unfold R
    linarith only [S,p,q]
  refine ⟨d,dp,B,(reciprocal_tail_integrable hj).const_mul _,fun w hw => ep.trans_le (near w hw).1,?_⟩
  intro x hx w hw
  let q := ‖w+(x:ℂ)‖
  obtain ⟨wi,wN⟩ := near w hw
  have wq : w.im ≤ q := by
    simpa only [q,add_im,ofReal_im,add_zero] using (im_le_norm (w+(x:ℂ)))
  have hq : ε ≤ q := wi.trans wq
  have qp : 0 < q := ep.trans_le hq
  have xp : 0 < 1+x := by linarith only [show 0 < x from hx]
  have xq : x ≤ q+R := by
    have h := norm_sub_le (w+(x:ℂ)) w
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hx.le] at h
    exact h.trans (add_le_add_right wN q)
  have H : 1+x ≤ K*q := by
    have e : (1+R) ≤ ((1+R)/ε)*q := by
      have F : 1 ≤ q/ε := (le_div_iff₀ ep).mpr (by simpa only [one_mul] using hq)
      have U := mul_le_mul_of_nonneg_left F (by positivity : 0 ≤ 1+R)
      convert U using 1 <;> ring
    unfold K
    linarith only [xq,e]
  have D : (1+x)^j ≤ K^j*q^j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ xp.le H j
  rw [norm_div,norm_pow,norm_real,Real.norm_of_nonneg (periodicWeight_bounds x).1]
  change periodicWeight x/q^j ≤ B x
  calc
    _ ≤ (1/8:ℝ)/q^j := div_le_div_of_nonneg_right (periodicWeight_bounds x).2 (by positivity)
    _ ≤ _ := by
      unfold B
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos qp _) (pow_pos xp _)).mpr
      linarith only [mul_le_mul_of_nonneg_left D (by norm_num : (0:ℝ) ≤ 1/8)]

private theorem rationalKernel_measurable (j : ℕ) (w : ℂ) :
    Measurable (fun x : ℝ => (periodicWeight x:ℂ)/(w+(x:ℂ))^j) :=
  (continuous_ofReal.measurable.comp periodicWeight_measurable).div (by fun_prop)

theorem rationalBinet_integrable {z : ℂ} (hz : 0 < z.im) :
    IntegrableOn (fun x : ℝ => (periodicWeight x:ℂ)/(z+(x:ℂ))^2) (Ioi 0) := by
  obtain ⟨d,dp,B,iB,_,H⟩ := rationalBinet_near_majorant hz (j := 2) le_rfl
  apply iB.mono' (rationalKernel_measurable 2 z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x hx
  exact H x hx z (mem_ball_self (by positivity))

theorem rationalBinet_differentiableAt {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ rationalBinet z := by
  obtain ⟨d,dp,B,iB,h,H⟩ := rationalBinet_near_majorant hz (j := 2) le_rfl
  unfold rationalBinet
  apply differentiableAt_integral_of_dominated_holomorphic dp
    (fun w _ => (rationalKernel_measurable 2 w).aestronglyMeasurable) _ _ iB
  · apply Eventually.of_forall
    intro x w hw
    have p : w+(x:ℂ) ≠ 0 := by
      intro e
      have ep := congrArg im e
      simp only [add_im,ofReal_im,add_zero,zero_im] at ep
      exact (h w hw).ne' ep
    have D : DifferentiableAt ℂ (fun _ : ℂ => (periodicWeight x:ℂ)) w := differentiableAt_const _
    exact (D.div ((differentiableAt_id.add_const (x:ℂ)).pow 2)
      (pow_ne_zero 2 p)).differentiableWithinAt
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x hx
    exact H x hx

theorem gamma_add_one_rationalBinet {z : ℂ} (hz : 0 < z.im) :
    Gamma (z+1) = Complex.exp ((z+1/2)*Complex.log z-z+
      ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+rationalBinet z) := by
  let U := {w : ℂ | 0 < w.im}
  let f (w : ℂ) := Gamma (w+1)
  let g (w : ℂ) := Complex.exp ((w+1/2)*Complex.log w-w+
    ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+rationalBinet w)
  have o : IsOpen U := isOpen_lt continuous_const continuous_im
  have hf : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ o
    intro w hw
    have p : 0 < w.im := hw
    have a (n : ℕ) : w+1 ≠ -(n:ℂ) := by
      intro e
      have q := congrArg im e
      simp only [add_im,one_im,add_zero,neg_im,natCast_im,neg_zero] at q
      exact p.ne' q
    exact ((differentiableAt_Gamma _ a).comp w
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ o
    intro w hw
    have p : 0 < w.im := hw
    have d := differentiableAt_log (show w ∈ slitPlane from Or.inr p.ne')
    exact (((((differentiableAt_id.add_const (1/2)).mul d).sub differentiableAt_id).add_const _).add
      (rationalBinet_differentiableAt p)).cexp.differentiableWithinAt
  have e : ∃ᶠ w : ℂ in 𝓝[≠] (1+I), f w = g w := by
    have e₀ : ∀ᶠ w : ℂ in 𝓝 (1+I), 0 < w.re :=
      (isOpen_re_gt 0).mem_nhds (show (1+I:ℂ) ∈ {w : ℂ | 0 < w.re} from by simp)
    have h : ∀ᶠ w : ℂ in 𝓝[≠] (1+I), 0 < w.re :=
      e₀.filter_mono nhdsWithin_le_nhds
    exact (h.mono fun w hw => by unfold f g; rw [rationalBinet_eq_moment hw,gamma_add_one_binet hw]).frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_im_gt 0).isPreconnected
    (show (1+I:ℂ) ∈ U from by simp [U]) e hz

theorem rationalBinet_im_nonpos {z : ℂ} (hz : 0 < z.im) (hr : 0 ≤ z.re) :
    (rationalBinet z).im ≤ 0 := by
  have e := integral_im (𝕜 := ℂ) (rationalBinet_integrable hz)
  change (∫ x in Ioi (0:ℝ), ((periodicWeight x:ℂ)/(z+(x:ℂ))^2).im) = (rationalBinet z).im at e
  rw [← e]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x hx
  rw [div_im,pow_two]
  simp only [ofReal_re,ofReal_im,mul_im,add_re,add_im,add_zero,zero_mul,zero_div,zero_sub,Pi.zero_apply]
  apply neg_nonpos.mpr
  have h : 0 ≤ z.re+x := add_nonneg hr hx.le
  have w := (periodicWeight_bounds x).1
  exact div_nonneg (mul_nonneg w (add_nonneg (mul_nonneg h hz.le) (mul_nonneg hz.le h)))
    (normSq_nonneg _)

end GLZ.Binet
