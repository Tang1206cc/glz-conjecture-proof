module

public import GLZ.SaddleRadialBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Real.Pi.Bounds

/-! The radial integral has a strictly positive real projection under the
local Jacobian estimate and the uniform tail bound. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter GLZ.GammaExpectation
open scoped Topology

theorem saddle_radial_power_tail {T p : ℝ} (hT : 0 ≤ T) (hp : 1 < p) :
    (IntegrableOn (fun t : ℝ => (1+t)^(-p)) (Ioi T)) ∧
      (∫ t in Ioi T, (1+t)^(-p)) = (1+T)^(1-p)/(p-1) := by
  have a : -p < -1 := by linarith only [hp]
  have b : -1 < T := by linarith only [hT]
  have I : IntegrableOn (fun t : ℝ => (1+t)^(-p)) (Ioi T) := by
    simpa only [add_comm (1:ℝ)] using integrableOn_add_rpow_Ioi_of_lt a b
  let G (t : ℝ) := (1+t)^(1-p)/(1-p)
  have D (t : ℝ) (ht : t ∈ Ici T) : HasDerivAt G ((1+t)^(-p)) t := by
    have tp : 0 < 1+t := by have q := hT.trans ht; positivity
    have d := (((hasDerivAt_id t).const_add (1:ℝ)).rpow_const
      (p := 1-p) (Or.inl (by simpa only [id_eq,add_comm] using tp.ne'))).div_const (1-p)
    convert d using 1
    · funext q
      simp only [G,id_eq,add_comm]
    · simp only [id_eq,add_comm t 1,mul_one,show 1-p-1 = -p by ring]
      field_simp [(sub_ne_zero.mpr hp.ne)]
  have L : Tendsto (fun t : ℝ => (1+t)^(1-p)) atTop (𝓝 0) := by
    rw [show 1-p = -(p-1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  have L' : Tendsto G atTop (𝓝 0) := by simpa only [G,zero_div] using L.div_const (1-p)
  refine ⟨I,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' D I L',zero_sub]
  change -((1+T)^(1-p)/(1-p)) = (1+T)^(1-p)/(p-1)
  rw [show 1-p = -(p-1) by ring,div_neg,neg_neg]

private theorem saddle_tail_scale {Λ : ℝ} (hΛ : 23 ≤ Λ) :
    8 ≤ Real.sqrt Λ*Real.sqrt Real.pi := by
  have a : 0 ≤ Λ := by linarith only [hΛ]
  apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt a,Real.sq_sqrt Real.pi_pos.le]
  have q := mul_le_mul hΛ Real.pi_gt_three.le
    (by norm_num) a
  exact (by norm_num : (8:ℝ)^2 ≤ 23*3).trans q

theorem saddleTail_error_mass {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) :
    (∫ t in Ioi (Λ/(4*m)), 62*Real.sqrt (m/Λ)*(1+t)^(3-m)) ≤
      (1/25)*gammaRadialMass (1/2) m := by
  have mp : 0 < m := by linarith only [hm]
  have lp : 0 < Λ := by linarith only [hΛ]
  have pp := Real.pi_pos
  have a : 1 < m-3 := by linarith only [hm]
  have b : 0 < m-4 := by linarith only [hm]
  let T := Λ/(4*m)
  let K := (1+T)^(-(m-4))
  have tp : 0 ≤ T := by unfold T; positivity
  have IK := (saddle_radial_power_tail tp a).2
  have D : 1-(m-3) = -(m-4) := by ring
  rw [D,show m-3-1 = m-4 by ring] at IK
  have M : m/(m-4) ≤ 51/50 := (div_le_iff₀ b).mpr (by linarith only [hm])
  have E : (62:ℝ)/(Real.sqrt Λ*Real.sqrt Real.pi) ≤ 62/8 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (saddle_tail_scale hΛ)
  have H := saddleCutoff_exp hm hΛ
  change K ≤ _ at H
  rw [integral_const_mul,show 3-m = -(m-3) by ring,IK,saddleHalfMass mp]
  change 62*Real.sqrt (m/Λ)*(K/(m-4)) ≤ _
  rw [Real.sqrt_div mp.le]
  have Eq : 62*(Real.sqrt m/Real.sqrt Λ)*(K/(m-4)) =
      (Real.sqrt Real.pi/Real.sqrt m)*
        ((62/(Real.sqrt Λ*Real.sqrt Real.pi))*(m/(m-4))*K) := by
    field_simp [b.ne', (Real.sqrt_pos.mpr lp).ne',(Real.sqrt_pos.mpr pp).ne',
      (Real.sqrt_pos.mpr mp).ne']
    linear_combination K*(Real.sq_sqrt mp.le)
  rw [Eq,mul_comm (1/25:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul (mul_le_mul E M (by positivity) (by norm_num)) H (by unfold K; positivity)
    (by norm_num)).trans (by norm_num)

theorem saddleRadial_projection {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ)
    (ht₀ : Λ/(4*m) ≤ 3/8) {F A E : ℝ → ℂ} {A₀ : ℝ} (hA : 0 < A₀)
    (iF : IntegrableOn F (Ioi 0))
    (main : ∀ t ∈ Ioc (0:ℝ) (Λ/(4*m)),
      F t = (((1+t)^(-m)*t^(-(1/2):ℝ):ℝ):ℂ)*A t*(1+E t))
    (ampLower : ∀ t ∈ Ioc (0:ℝ) (Λ/(4*m)), (3/8)*A₀*(1+t)^(-3:ℝ) ≤ (A t).re)
    (ampUpper : ∀ t ∈ Ioc (0:ℝ) (Λ/(4*m)), ‖A t‖ ≤ A₀*(1+t)^3)
    (jac : ∀ t ∈ Ioc (0:ℝ) (Λ/(4*m)), ‖E t‖ ≤ (8*m/Λ)*t)
    (tail : ∀ t ∈ Ioi (Λ/(4*m)),
      ‖F t‖ ≤ A₀*(62*Real.sqrt (m/Λ)*(1+t)^(3-m))) :
    (1/50)*A₀*gammaRadialMass (1/2) m ≤ (∫ t in Ioi (0:ℝ), F t).re := by
  let T := Λ/(4*m)
  let J := Ioc (0:ℝ) T
  let K := Ioi T
  let q := (8/11:ℝ)*(m-3)
  let L (t : ℝ) := ((3/8)*A₀)*gammaRadialWeight (1/2) (m+3) t
  let U (t : ℝ) := (A₀*(8*m/Λ))*gammaRadialWeight (3/2) q t
  let V (t : ℝ) := A₀*(62*Real.sqrt (m/Λ)*(1+t)^(3-m))
  let M := gammaRadialMass (1/2) m
  have mp : 0 < m := by linarith only [hm]
  have lp : 0 < Λ := by linarith only [hΛ]
  have qp : 0 < q := by unfold q; linarith only [hm]
  have b : 0 < m-3 := by linarith only [hm]
  have Tp : 0 < T := by unfold T; positivity
  have jSub : J ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have kSub : K ⊆ Ioi 0 := Ioi_subset_Ioi Tp.le
  have iR : IntegrableOn (fun t => (F t).re) (Ioi 0) := iF.re
  have iL : IntegrableOn L (Ioi 0) :=
    (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) (by positivity : 0 < m+3)).const_mul _
  have iU : IntegrableOn U (Ioi 0) :=
    (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 3/2) qp).const_mul _
  have iV : IntegrableOn V K := by
    unfold V
    rw [show 3-m = -(m-3) by ring]
    exact (((saddle_radial_power_tail Tp.le (by linarith only [hm] : 1 < m-3)).1).const_mul _).const_mul _
  have jPoint (t : ℝ) (ht : t ∈ J) : L t-U t ≤ (F t).re := by
    let X := (1+t)^(-m)*t^(-(1/2):ℝ)
    let α := (3/8:ℝ)*A₀
    let β := A₀*(8*m/Λ)
    have tp : 0 < t := ht.1
    have w : 0 < 1+t := by positivity
    have X₀ : 0 ≤ X := by unfold X; positivity
    have A₁ := ampLower t ht
    have A₂ := ampUpper t ht
    have E₀ := jac t ht
    have e : (F t).re = X*((A t).re+(A t*E t).re) := by
      rw [main t ht,mul_assoc,mul_add,mul_one,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,add_re]
    have l : L t ≤ X*(A t).re := by
      apply le_trans _ (mul_le_mul_of_nonneg_left A₁ X₀)
      have h := saddlePower_exp_lower (show 0 ≤ m+3 by positivity) tp.le
      have W : X*(α*(1+t)^(-3:ℝ)) = α*(t^(-(1/2):ℝ)*(1+t)^(-(m+3))) := by
        unfold X
        rw [show -(m+3) = -m+(-3) by ring,Real.rpow_add w]
        ring
      change L t ≤ X*(α*(1+t)^(-3:ℝ))
      rw [W]
      unfold L gammaRadialWeight
      change α*(t^((1:ℝ)/2-1)*Real.exp (-(m+3)*t)) ≤ _
      rw [show (1/2-1:ℝ) = -(1/2) by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by unfold α; positivity)
    have n : ‖A t*E t‖ ≤ A₀*(1+t)^3*((8*m/Λ)*t) := by
      rw [norm_mul]
      exact mul_le_mul A₂ E₀ (norm_nonneg _) (by positivity)
    have u : X*‖A t*E t‖ ≤ U t := by
      apply (mul_le_mul_of_nonneg_left n X₀).trans
      have P : (1+t)^(-(m-3)) ≤ Real.exp (-q*t) := by
        have p := saddlePower_exp_upper b.le tp.le ht.2
        apply p.trans
        apply Real.exp_le_exp.mpr
        have h : q ≤ (m-3)/(1+T) := by
          unfold q
          have z : (8/11:ℝ) ≤ 1/(1+T) := by
            apply (le_div_iff₀ (by positivity : 0 < 1+T)).mpr
            linarith only [ht₀]
          have v := mul_le_mul_of_nonneg_left z b.le
          simpa only [mul_comm (8/11:ℝ),mul_one_div] using v
        exact mul_le_mul_of_nonneg_right (neg_le_neg h) tp.le
      have eq : X*(A₀*(1+t)^3*((8*m/Λ)*t)) = β*(t^(1/2:ℝ)*(1+t)^(-(m-3))) := by
        unfold X β
        have cast₃ : (1+t)^(3:ℝ) = (1+t)^(3:ℕ) := Real.rpow_natCast _ 3
        rw [show -(m-3) = -m+3 by ring,Real.rpow_add w,cast₃,
          show (1/2:ℝ) = -(1/2)+1 by norm_num,Real.rpow_add tp,Real.rpow_one]
        ring
      rw [eq]
      change β*(t^(1/2:ℝ)*(1+t)^(-(m-3))) ≤ β*(t^(3/2-1:ℝ)*Real.exp (-q*t))
      rw [show (3/2-1:ℝ) = 1/2 by norm_num]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left P (by positivity)) (by unfold β; positivity)
    have d := mul_le_mul_of_nonneg_left ((abs_le.mp (abs_re_le_norm (A t*E t))).1) X₀
    rw [e,mul_add]
    linarith only [l,u,d]
  have jMass : (∫ t in J, L t)-(∫ t in J, U t) ≤ ∫ t in J, (F t).re := by
    rw [← integral_sub (iL.mono_set jSub) (iU.mono_set jSub)]
    exact setIntegral_mono_on ((iL.mono_set jSub).sub (iU.mono_set jSub)) (iR.mono_set jSub)
      measurableSet_Ioc jPoint
  have LM : (3/8)*A₀*((96/100)*M) ≤ ∫ t in J, L t := by
    unfold L
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (saddleLeading_mass_lower hm hΛ) (by positivity)
  have UM : (∫ t in J, U t) ≤ A₀*((3/10)*M) := by
    have h : (∫ t in J, U t) ≤ ∫ t in Ioi (0:ℝ), U t := by
      apply setIntegral_mono_set iU _ (Eventually.of_forall (fun _ ht => jSub ht))
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
      unfold U gammaRadialWeight
      positivity
    refine h.trans ?_
    unfold U
    rw [integral_const_mul,integral_gammaRadialWeight (by norm_num) qp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (saddleLocal_error_mass hm hΛ) hA.le
  have kMass : -(A₀*((1/25)*M)) ≤ ∫ t in K, (F t).re := by
    have h : (∫ t in K, -V t) ≤ ∫ t in K, (F t).re := by
      apply setIntegral_mono_on iV.neg (iR.mono_set kSub) measurableSet_Ioi
      intro t ht
      exact (neg_le_neg (tail t ht)).trans ((abs_le.mp (abs_re_le_norm (F t))).1)
    rw [integral_neg] at h
    refine le_trans (neg_le_neg ?_) h
    unfold V
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (saddleTail_error_mass hm hΛ) hA.le
  change _ ≤ RCLike.re (∫ t in Ioi (0:ℝ), F t)
  rw [← integral_re iF]
  change _ ≤ ∫ t in Ioi (0:ℝ), (F t).re
  rw [← Ioc_union_Ioi_eq_Ioi Tp.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (iR.mono_set jSub) (iR.mono_set kSub)]
  change (1/50)*A₀*M ≤ _
  linarith only [jMass,LM,UM,kMass]

end GLZ.PositivePhase
