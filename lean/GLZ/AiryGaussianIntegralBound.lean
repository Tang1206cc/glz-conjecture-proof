module

public import GLZ.AiryGaussianError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Integration of the polynomial Gaussian bound gives the turning
error in a form that can be averaged with the radial Gamma density. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set MeasureTheory

theorem integral_slantKernelError_le {ν β t : ℝ} (hν : 0 ≤ ν)
    (hβ : β ∈ Ioc (0:ℝ) (17/50)) (ht : 0 < t) :
    let q := (6/5:ℝ)*β*t
    (∫ v in (0:ℝ)..(Real.pi/2-β), slantKernelError ν β t v) ≤
      (t/60)*(gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q) := by
  let L := Real.pi/2-β
  let q := (6/5:ℝ)*β*t
  let F (v : ℝ) := slantKernelError ν β t v
  let G (d : ℕ) (v : ℝ) := (β+Real.sqrt 2*v)^d*Real.exp (-q*v^2)
  let H (v : ℝ) := (t/60)*(G 5 v+(4/5)*G 7 v)
  have L₀ : 0 ≤ L := by unfold L; linarith only [hβ.2,Real.pi_gt_three]
  have q₀ : 0 < q := by unfold q; have hp := hβ.1; positivity
  obtain ⟨i₅,g₅⟩ : IntegrableOn (G 5) (Ioi 0) ∧
      (∫ v in Ioi (0:ℝ), G 5 v) = gaussianPolynomialMoment 5 β q :=
    gaussianPolynomial_integral q₀ 5
  obtain ⟨i₇,g₇⟩ : IntegrableOn (G 7) (Ioi 0) ∧
      (∫ v in Ioi (0:ℝ), G 7 v) = gaussianPolynomialMoment 7 β q :=
    gaussianPolynomial_integral q₀ 7
  have iH : IntegrableOn H (Ioi 0) := (i₅.add (i₇.const_mul (4/5))).const_mul (t/60)
  have cF : Continuous F := by unfold F slantKernelError; fun_prop
  have iF : IntegrableOn F (Ioc 0 L) :=
    cF.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h (v : ℝ) (hv : v ∈ Ioc 0 L) : F v ≤ H v := by
    have E := slantKernelError_le_gaussian hν ⟨hβ.1.le,hβ.2⟩ ht.le ⟨hv.1.le,hv.2⟩
    unfold F H G q
    exact E.trans_eq (by rw [show -((6/5:ℝ)*β*t) = -(6/5)*β*t by ring]; ring)
  have J : (∫ v in Ioi (0:ℝ), H v) =
      (t/60)*(gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q) := by
    unfold H
    rw [integral_const_mul,integral_add i₅ (i₇.const_mul (4/5)),integral_const_mul,g₅,g₇]
  change (∫ v in (0:ℝ)..L, F v) ≤ _
  rw [intervalIntegral.integral_of_le L₀,← J]
  apply (setIntegral_mono_on iF (iH.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc h).trans
  apply setIntegral_mono_set iH _ (ae_of_all _ (fun _ (hv : _ ∈ Ioc 0 L) => hv.1))
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with v hv
  unfold H G
  have p := hβ.1
  have vp : 0 < v := hv
  positivity

private theorem airy_cubic_tail_linear_bound {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    (∫ v in Ioi L, Real.exp (-((2/3)*t)*v^3)) ≤ 3/(2*t*L^2) := by
  let A := (2/3:ℝ)*t
  let B := A*L^2
  have ap : 0 < A := by unfold A; positivity
  have bp : 0 < B := mul_pos ap (sq_pos_of_pos hL)
  have iF : IntegrableOn (fun v : ℝ => Real.exp (-A*v^3)) (Ioi (0:ℝ)) := by
    simpa only [Real.rpow_zero,one_mul,Real.rpow_natCast,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 0) (b := A)
        (by norm_num) (by norm_num) ap
  have I := integrableOn_exp_mul_Ioi (a := -B) (neg_lt_zero.mpr bp) L
  have e (v : ℝ) (hv : v ∈ Ioi L) : Real.exp (-A*v^3) ≤ Real.exp (-B*v) := by
    have vp := hL.trans hv
    apply Real.exp_le_exp.mpr
    have q := pow_le_pow_left₀ hL.le hv.le 2
    have d := mul_le_mul_of_nonneg_right q vp.le
    have r := mul_le_mul_of_nonneg_left d ap.le
    unfold B
    nlinarith only [r]
  change (∫ v in Ioi L, Real.exp (-A*v^3)) ≤ _
  apply (setIntegral_mono_on (iF.mono_set (Ioi_subset_Ioi hL.le)) I measurableSet_Ioi e).trans
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr bp),div_neg,neg_div,neg_neg,
    show 3/(2*t*L^2) = 1/B by unfold B A; ring]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) hL.le)) bp.le

theorem turningContourError_gaussian_bound {ν β t : ℝ} (hν : 9/10 ≤ ν)
    (hβ : β ∈ Ioc (0:ℝ) (17/50)) (ht : 0 < t) :
    let q := (6/5:ℝ)*β*t
    turningContourError ν β t ≤
      (11/10)*(t*β^6/360)+
        (Real.sqrt 2*t/60)*(gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q)+3/t := by
  let L := Real.pi/2-β
  let q := (6/5:ℝ)*β*t
  have np : 0 < ν := by linarith only [hν]
  have L₁ : (6/5:ℝ) ≤ L := by unfold L; linarith only [hβ.2,Real.pi_gt_d2]
  have Lp : 0 < L := (by norm_num : (0:ℝ) < 6/5).trans_le L₁
  have c : Real.cosh β ≤ 11/10 := by
    have C := cosh_le_quadratic_of_small hβ.1.le (by linarith only [hβ.2])
    linarith only [C,pow_le_pow_left₀ hβ.1.le hβ.2 2]
  have V : t*β^6*Real.cosh β/360 ≤ (11/10)*(t*β^6/360) := by
    have K := mul_le_mul_of_nonneg_left c (show 0 ≤ t*β^6/360 by
      have p := hβ.1; positivity)
    linarith only [K,show t*β^6/360*Real.cosh β = t*β^6*Real.cosh β/360 by ring,
      show t*β^6/360*(11/10) = (11/10)*(t*β^6/360) by ring]
  have S := mul_le_mul_of_nonneg_left (integral_slantKernelError_le np.le hβ ht) (Real.sqrt_nonneg 2)
  have E : Real.exp (-(2*t*ν)*L)/(2*t*ν) ≤ 1/t := by
    have tp : 0 < 2*t*ν := by positivity
    calc
      _ ≤ 1/(2*t*ν) := div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tp.le) Lp.le)) tp.le
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one ht (by nlinarith only [mul_le_mul_of_nonneg_left hν ht.le,ht])
  have T : Real.sqrt 2*(∫ v in Ioi L, Real.exp (-((2/3)*t)*v^3)) ≤ 2/t := by
    have r : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have b := airy_cubic_tail_linear_bound ht Lp
    have B := (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg 2)).trans
      (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 3/(2*t*L^2)))
    apply B.trans
    rw [← mul_div_assoc,show (3/2:ℝ)*3 = 9/2 by norm_num]
    apply (div_le_div_iff₀ (by positivity : 0 < 2*t*L^2) ht).mpr
    have D := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/5) L₁ 2
    nlinarith only [mul_le_mul_of_nonneg_left D ht.le,ht]
  unfold turningContourError
  change _+Real.sqrt 2*(∫ v in (0:ℝ)..L, slantKernelError ν β t v)+
    Real.exp (-(2*t*ν)*L)/(2*t*ν)+Real.sqrt 2*(∫ v in Ioi L, _) ≤ _
  have hS : Real.sqrt 2*(∫ v in (0:ℝ)..L, slantKernelError ν β t v) ≤
      (Real.sqrt 2*t/60)*(gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q) :=
    S.trans_eq (by unfold q; ring)
  unfold q at hS
  exact (add_le_add (add_le_add (add_le_add V hS) E) T).trans_eq (by ring)

end GLZ.PositivePhase
