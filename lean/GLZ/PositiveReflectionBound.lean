module

public import GLZ.PositiveReflectedBranch
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-! Bounds for the reflected branch after tilting the radial variable
by forty-five degrees. The left segment uses the cubic decay at the turn. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.ExteriorGamma

noncomputable def reflectionTiltRate (A B b : ℝ) : ℝ :=
  reflectionClock A B b+Real.pi*reflectionNu A B b

noncomputable def tiltRadialMajorant (A B b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  3*(t^N*gammaWeight (A*b) (B*b) t)*Real.exp (-reflectionTiltRate A B b*t)

private theorem tiltRadialMajorant_nonneg {A B b : ℝ} (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tiltRadialMajorant A B b N t := by unfold tiltRadialMajorant gammaWeight; positivity

private theorem norm_tiltDensity_le {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {t : ℝ} (ht : 0 < t) {z : ℂ} {x : ℝ}
    (hx : reflectionTiltRate A B b+x ≤
      (branchLaplacePhase A B b (reflectionShift A b) z*(1+I)).re) :
    ‖branchDensity A B b (reflectionShift A b) N (1+I) t z‖ ≤
      tiltRadialMajorant A B b N t*Real.exp (-x*t) := by
  let W := reflectionTiltRate A B b
  let s := 1+I
  let D := branchLaplacePhase A B b (reflectionShift A b) z
  have E : ‖Complex.exp (-(D*s)*(t:ℂ))‖ ≤ Real.exp (-(W+x)*t) := by
    rw [Complex.norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hx) ht.le
  unfold branchDensity rotatedIntegrand
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le]
  calc
    _ ≤ t^N*Real.exp (-(W+x)*t)*(3*gammaWeight (A*b) (B*b) t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left E (pow_nonneg ht.le _))
        (norm_reflectionAmplitude_tilt_le hA hB hb ht) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show -(W+x)*t = -(W*t)+ -(x*t) by ring,Real.exp_add]
      unfold tiltRadialMajorant W
      ring

private theorem norm_setIntegral_of_pointwise {S : Set ℝ} (hS : MeasurableSet S)
    {f : ℝ → ℂ} {g : ℝ → ℝ} (hf : ContinuousOn f S) (hg : IntegrableOn g S)
    (h : ∀ x ∈ S, ‖f x‖ ≤ g x) :
    ‖∫ x in S, f x‖ ≤ ∫ x in S, g x :=
  norm_integral_le_of_norm_le hg ((ae_restrict_mem hS).mono h)

theorem reflectedBridgeRate {A B b δ : ℝ} (hAB : B ≤ A) (hb : 0 ≤ b)
    (hn : 0 ≤ reflectionNu A B b) (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) :
    reflectionTiltRate A B b ≤
      (branchLaplacePhase A B b (reflectionShift A b) (shiftedPoint 0 δ)*(1+I)).re := by
  have K := tilted_reflected_phase_ge hb hAB hn hδ (v := 0)
  rw [shifted_bridge_im,add_comm] at K
  exact K

theorem reflectedRightRate {A B b v : ℝ} (hAB : B ≤ A) (hb : 0 ≤ b)
    (hn : 0 ≤ reflectionNu A B b) :
    reflectionTiltRate A B b+2*reflectionNu A B b*v ≤
      (branchLaplacePhase A B b (reflectionShift A b) (v:ℂ)*(1+I)).re := by
  have K := tilted_reflected_phase_ge hb hAB hn (v := v)
    (δ := Real.pi/2) ⟨Real.pi_div_two_pos.le,le_rfl⟩
  rw [shiftedPoint_real,shifted_right_im] at K
  unfold reflectionTiltRate
  linarith only [K]

theorem norm_reflected_left_integral {A B b t : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : reflectionNu A B b ∈ Icc (0:ℝ) 1) (N : ℕ) (ht : 0 < t) :
    ‖∫ v in Iic (0:ℝ), branchDensity A B b (reflectionShift A b) N (1+I) t (shiftedPoint v 0)‖ ≤
      tiltRadialMajorant A B b N t*(1+3/t) := by
  let J := tiltRadialMajorant A B b N t
  let F (v : ℝ) := branchDensity A B b (reflectionShift A b) N (1+I) t (shiftedPoint v 0)
  let G (v : ℝ) := J*Real.exp ((t/3)*v)
  let S := Iic (-1:ℝ)
  let T := Ioc (-1:ℝ) 0
  have ap := hB.trans hAB
  have jp : 0 ≤ J := tiltRadialMajorant_nonneg N ht.le
  have cF : Continuous F := by
    unfold F branchDensity rotatedIntegrand branchLaplacePhase complexReflectionPhase shiftedPoint
    fun_prop
  have t₀ : 0 < t/3 := by positivity
  have iG : IntegrableOn G S := (integrableOn_exp_mul_Iic t₀ (-1)).const_mul J
  have iJ : IntegrableOn (fun _ : ℝ => J) T :=
    (continuous_const.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hG (v : ℝ) (hv : v ∈ S) : ‖F v‖ ≤ G v := by
    have l : v ≤ -1 := hv
    have h : v ≤ 0 := by linarith only [l]
    have C := reflected_left_cubic_rate hb.le hAB.le hν h
    have x : |v| ≤ |v|^3 := by
      rw [abs_of_nonpos h]
      have E : 1 ≤ -v := by linarith only [l]
      nlinarith only [mul_nonneg (sub_nonneg.mpr E) (by positivity : 0 ≤ (-v)^2+(-v)),
        E]
    have k : reflectionTiltRate A B b+|v|/3 ≤ _ := (by linarith only [x] : 
      reflectionTiltRate A B b+|v|/3 ≤ reflectionTiltRate A B b+|v|^3/3).trans C
    have D := norm_tiltDensity_le ap hB hb N ht k
    change ‖F v‖ ≤ _
    rw [abs_of_nonpos h,show -(-v/3)*t = (t/3)*v by ring] at D
    exact D
  have hJ (v : ℝ) (hv : v ∈ T) : ‖F v‖ ≤ J := by
    have l : v ≤ 0 := hv.2
    have C := reflected_left_cubic_rate hb.le hAB.le hν l
    have h : reflectionTiltRate A B b+0 ≤ _ :=
      (by linarith only [show 0 ≤ |v|^3/3 by positivity] :
        reflectionTiltRate A B b+0 ≤ reflectionTiltRate A B b+|v|^3/3).trans C
    simpa only [neg_zero,zero_mul,Real.exp_zero,mul_one] using norm_tiltDensity_le ap hB hb N ht h
  have iS : IntegrableOn F S := iG.mono' cF.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Iic).mono hG)
  have iT : IntegrableOn F T := iJ.mono' cF.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono hJ)
  have BG : (∫ v in S, G v) ≤ J*(3/t) := by
    unfold G S
    rw [integral_const_mul,integral_exp_mul_Iic t₀]
    apply mul_le_mul_of_nonneg_left _ jp
    rw [show 3/t = 1/(t/3) by ring]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) t₀.le
  have BJ : (∫ _ in T, J) = J := by
    unfold T
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0),intervalIntegral.integral_const]
    simp
  have U : S ∪ T = Iic (0:ℝ) := Iic_union_Ioc_eq_Iic (by norm_num)
  change ‖∫ v in Iic (0:ℝ), F v‖ ≤ _
  rw [← U,setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc iS iT]
  calc
    _ ≤ ‖∫ v in S, F v‖+‖∫ v in T, F v‖ := norm_add_le _ _
    _ ≤ J*(3/t)+J := add_le_add ((norm_setIntegral_of_pointwise measurableSet_Iic cF.continuousOn iG hG).trans BG)
      ((norm_setIntegral_of_pointwise measurableSet_Ioc cF.continuousOn iJ hJ).trans_eq BJ)
    _ = _ := by ring

theorem norm_reflected_bridge_integral {A B b t : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : 0 ≤ reflectionNu A B b) (N : ℕ) (ht : 0 < t) :
    ‖∫ v in Icc (0:ℝ) (Real.pi/2),
      branchDensity A B b (reflectionShift A b) N (1+I) t (shiftedPoint 0 v)‖ ≤
      tiltRadialMajorant A B b N t*2 := by
  let J := tiltRadialMajorant A B b N t
  let F (v : ℝ) := branchDensity A B b (reflectionShift A b) N (1+I) t (shiftedPoint 0 v)
  let T := Icc (0:ℝ) (Real.pi/2)
  have cF : Continuous F := by
    unfold F branchDensity rotatedIntegrand branchLaplacePhase complexReflectionPhase shiftedPoint
    fun_prop
  have iJ : IntegrableOn (fun _ : ℝ => J) T := continuous_const.continuousOn.integrableOn_Icc
  have h (v : ℝ) (hv : v ∈ T) : ‖F v‖ ≤ J := by
    have H := reflectedBridgeRate hAB.le hb.le hν hv
    have K := norm_tiltDensity_le (hB.trans hAB) hB hb N ht (x := 0) (by simpa only [add_zero] using H)
    simpa only [neg_zero,zero_mul,Real.exp_zero,mul_one] using K
  apply (norm_setIntegral_of_pointwise measurableSet_Icc cF.continuousOn iJ h).trans
  change (∫ _ in T, J) ≤ _
  unfold T
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm (Real.pi/2)]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_four]) (tiltRadialMajorant_nonneg N ht.le)

theorem norm_reflected_right_integral {A B b t : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : 0 < reflectionNu A B b) (N : ℕ) (ht : 0 < t) :
    ‖∫ v in Ioi (0:ℝ), branchDensity A B b (reflectionShift A b) N (1+I) t (v:ℂ)‖ ≤
      tiltRadialMajorant A B b N t*(1/(2*reflectionNu A B b*t)) := by
  let J := tiltRadialMajorant A B b N t
  let L := 2*reflectionNu A B b*t
  let F (v : ℝ) := branchDensity A B b (reflectionShift A b) N (1+I) t (v:ℂ)
  let G (v : ℝ) := J*Real.exp (-L*v)
  have cF : Continuous F := by
    unfold F branchDensity rotatedIntegrand branchLaplacePhase complexReflectionPhase
    fun_prop
  have lp : 0 < L := mul_pos (mul_pos (by norm_num) hν) ht
  have iG : IntegrableOn G (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos lp) 0).const_mul J
  have h (v : ℝ) (_ : v ∈ Ioi (0:ℝ)) : ‖F v‖ ≤ G v := by
    have K := norm_tiltDensity_le (hB.trans hAB) hB hb N ht (reflectedRightRate hAB.le hb.le hν.le (v := v))
    change ‖F v‖ ≤ _
    rw [show -(2*reflectionNu A B b*v)*t = -L*v by unfold L; ring] at K
    exact K
  apply (norm_setIntegral_of_pointwise measurableSet_Ioi cF.continuousOn iG h).trans_eq
  unfold G
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos lp),mul_zero,Real.exp_zero]
  change J*(-1/(-L)) = J*(1/L)
  simp

end GLZ.PositivePhase
