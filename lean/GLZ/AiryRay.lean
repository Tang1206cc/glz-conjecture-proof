module

public import GLZ.AirySeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The cubic Airy contour on the ray of angle pi/3. Expansion under the
integral identifies it with the two already certified real series. -/

@[expose] public section

namespace GLZ.AirySeries

open Complex MeasureTheory Set NormedSpace Finset

noncomputable def rayDirection : ℂ := Complex.exp ((Real.pi/3:ℝ)*I)

noncomputable def cubicMoment (n : ℕ) : ℝ :=
  ∫ t in Ioi (0:ℝ), t^n*Real.exp (-(1/3)*t^3)

noncomputable def rayValue (x : ℝ) : ℝ :=
  (∫ t in Ioi (0:ℝ), rayDirection*Complex.exp
    ((-(1/3:ℝ)*t^3:ℝ)+(x:ℂ)*(t:ℂ)*rayDirection)).im

private theorem direction_cube : rayDirection^3 = -(1:ℂ) := by
  rw [rayDirection,← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

private theorem direction_norm : ‖rayDirection‖ = 1 := by
  rw [rayDirection,norm_exp]
  simp [mul_re]

private theorem cubicMoment_eq (n : ℕ) :
    cubicMoment n = (1/3:ℝ)^(-((n:ℝ)+1)/3)*(1/3)*Real.Gamma (((n:ℝ)+1)/3) := by
  simpa only [cubicMoment,Real.rpow_natCast,show (3:ℝ) = (3:ℕ) by norm_num] using
    (_root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := (n:ℝ)) (b := 1/3)
      (by norm_num) (by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]) (by norm_num))

theorem cubicMoment_pos (n : ℕ) : 0 < cubicMoment n := by
  rw [cubicMoment_eq]
  exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))

private theorem cubicMoment_succ₃ (n : ℕ) : cubicMoment (n+3) = ((n:ℝ)+1)*cubicMoment n := by
  let u := ((n:ℝ)+1)/3
  have up : 0 < u := by dsimp [u]; positivity
  have e : (((n+3:ℕ):ℝ)+1)/3 = u+1 := by push_cast; dsimp [u]; ring
  rw [cubicMoment_eq,cubicMoment_eq,e,Real.Gamma_add_one up.ne',
    show -((n:ℝ)+1)/3 = -u by dsimp [u]; ring,
    show -(((n+3:ℕ):ℝ)+1)/3 = -u+(-1) by rw [neg_div,e]; ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 1/3),Real.rpow_neg_one]
  dsimp [u]
  ring

private noncomputable def realTerm (x : ℝ) (n : ℕ) : ℝ :=
  (rayDirection^(n+1)).im*(cubicMoment n*x^n/(n.factorial:ℝ))

private theorem cubic_exp_major_integrable (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(1/3)*t^3+|x| *t)) (Ioi 0) := by
  let C := 1+6*|x|
  have Cp : 0 < C := by dsimp [C]; positivity
  have I : IntegrableOn (fun t : ℝ => Real.exp (-(1/6)*t^3)) (Ioi 0) := by
    simpa only [Real.rpow_zero,one_mul,Real.rpow_natCast,show (3:ℝ) = (3:ℕ) by norm_num] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 0) (b := 1/6)
        (by norm_num) (by norm_num) (by norm_num))
  apply (I.const_mul (Real.exp (|x| *C))).mono'
  · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-(1/3)*t^3+|x| *t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp]
    by_cases e : t ≤ C
    · linarith [mul_le_mul_of_nonneg_left e (abs_nonneg x),pow_nonneg ht.le 3]
    · have c1 : 1 ≤ t := by dsimp [C] at e; linarith [abs_nonneg x]
      have c2 : 6*|x| ≤ t := by dsimp [C] at e; linarith
      have q : t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr c1) ht.le]
      have b := mul_le_mul_of_nonneg_right (c2.trans q) ht.le
      nlinarith [mul_nonneg (abs_nonneg x) Cp.le]

private theorem realTerm_hasSum (x : ℝ) : HasSum (realTerm x) (rayValue x) := by
  let w := rayDirection
  let E (t : ℝ) := Real.exp (-(1/3)*t^3)
  let T (n : ℕ) (t : ℝ) : ℂ :=
    w^(n+1)*Complex.ofReal (x^n/(n.factorial:ℝ)*(t^n*E t))
  let U (n : ℕ) (t : ℝ) := E t*((|x| *t)^n/(n.factorial:ℝ))
  let μ := volume.restrict (Ioi (0:ℝ))
  have ae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have r (t : ℝ) : HasSum (fun n : ℕ => U n t) (E t*Real.exp (|x| *t)) := by
    have h : HasSum (fun n : ℕ => (|x| *t)^n/(n.factorial:ℝ)) (Real.exp (|x| *t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact expSeries_div_hasSum_exp _
    exact h.mul_left _
  have c (t : ℝ) : HasSum (fun n : ℕ => T n t)
      (w*Complex.exp (Complex.ofReal (-(1/3)*t^3)+(x:ℂ)*(t:ℂ)*w)) := by
    have p := expSeries_div_hasSum_exp ((x:ℂ)*(t:ℂ)*w)
    rw [← Complex.exp_eq_exp_ℂ] at p
    rw [Complex.exp_add, ← ofReal_exp, ← mul_assoc]
    apply (p.mul_left (w*(E t:ℂ))).congr_fun
    intro n
    dsimp [T,E]
    push_cast
    rw [mul_pow,mul_pow,pow_succ]
    ring
  have I : Integrable (fun t => ∑' n : ℕ, U n t) μ := by
    have q : (fun t => ∑' n : ℕ, U n t) = fun t => Real.exp (-(1/3)*t^3+|x| *t) := by
      funext t
      rw [(r t).tsum_eq,Real.exp_add]
    rw [q]
    exact cubic_exp_major_integrable x
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := T) U
    (fun n => (by unfold T E; fun_prop : Continuous (T n)).aestronglyMeasurable)
    (fun n => ae.mono fun t ht => by
      have epos : |E t| = E t := abs_of_pos (Real.exp_pos _)
      simp only [T,U,norm_mul,norm_pow,show ‖w‖ = 1 from direction_norm,one_pow,
        one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_pow,
        abs_of_nonneg (Nat.cast_nonneg n.factorial : 0 ≤ (n.factorial:ℝ)),
        abs_of_pos ht,epos,mul_pow]
      ring_nf
      exact le_rfl)
    (ae_of_all _ fun t => (r t).summable) I (ae_of_all _ c)
  have g (n : ℕ) : (∫ t, T n t ∂μ) =
      w^(n+1)*Complex.ofReal (cubicMoment n*x^n/(n.factorial:ℝ)) := by
    have z : (∫ t, Complex.ofReal (t^n*E t) ∂μ) = Complex.ofReal (cubicMoment n) :=
      integral_ofReal (f := fun t => t^n*E t)
    have eq : T n = (fun t => (w^(n+1)*Complex.ofReal (x^n/(n.factorial:ℝ)))*
      Complex.ofReal (t^n*E t)) := by
      funext t
      simp only [T,ofReal_mul,mul_assoc]
    rw [eq,integral_const_mul,z]
    push_cast
    ring
  have H := Complex.imCLM.hasSum h
  change HasSum (fun n => (∫ t, T n t ∂μ).im) (rayValue x) at H
  apply H.congr_fun
  intro n
  rw [g,Complex.mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
  rfl

private theorem realTerm_succ₃ (x : ℝ) (n : ℕ) :
    realTerm x (n+3) =
      -realTerm x n*x^3/(((n+3:ℕ):ℝ)*((n+2:ℕ):ℝ)) := by
  have d : rayDirection^(n+3+1) = -rayDirection^(n+1) := by
    rw [show n+3+1 = (n+1)+3 by omega,pow_add,direction_cube,mul_neg, mul_one]
  rw [realTerm,realTerm,d,neg_im,cubicMoment_succ₃,pow_add]
  simp only [show n+3 = ((n+1)+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have p : (0:ℝ) < (n:ℝ)+1 := by positivity
  field_simp [p.ne',show (n.factorial:ℝ) ≠ 0 by positivity]
  ring

/-- The initial coefficient selected by the upper Airy ray. -/
noncomputable def initial (j : ℕ) : ℝ :=
  (rayDirection^(j+1)).im*(cubicMoment j/(j.factorial:ℝ))

private theorem realTerm_subseries (x : ℝ) (j n : ℕ) :
    realTerm x (j+3*n) = initial j*term j x n := by
  induction n with
  | zero =>
    simp only [mul_zero,add_zero,realTerm,initial,term]
    ring
  | succ n ih =>
    rw [show j+3*(n+1) = (j+3*n)+3 by omega,realTerm_succ₃,ih,term]
    rw [show j+3*(n+1) = (j+3*n)+3 by omega,show (j+3*n)+3-1 = (j+3*n)+2 by omega]
    ring

private theorem realTerm_mod_two (x : ℝ) (n : ℕ) : realTerm x (2+3*n) = 0 := by
  have E : rayDirection^(2+3*n+1) = (((-1:ℝ)^(n+1):ℝ):ℂ) := by
    rw [show 2+3*n+1 = 3*(n+1) by omega,pow_mul,direction_cube]
    simp only [ofReal_pow,ofReal_neg,ofReal_one]
  rw [realTerm,E,ofReal_im,zero_mul]

private theorem initial_pos {j : ℕ} (hj : j ≤ 1) : 0 < initial j := by
  have e : rayDirection^(j+1) = Complex.exp (Complex.ofReal (((j:ℝ)+1)*(Real.pi/3))*I) := by
    rw [rayDirection,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have a : 0 < ((j:ℝ)+1)*(Real.pi/3) := by positivity
  have b : ((j:ℝ)+1)*(Real.pi/3) < Real.pi := by
    have j1 : (j:ℝ) ≤ 1 := by exact_mod_cast hj
    nlinarith [mul_nonneg (sub_nonneg.mpr j1) Real.pi_pos.le]
  have q : 0 < (rayDirection^(j+1)).im := by
    rw [e,Complex.exp_im]
    simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,mul_one,mul_zero,add_zero,sub_zero,
      Real.exp_zero,one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi a b
  exact mul_pos q (div_pos (cubicMoment_pos _) (by positivity))

/-- The contour selects a positive combination of both Airy solutions. -/
theorem rayValue_series (x : ℝ) :
    rayValue x = initial 0*fundamental 0 x+initial 1*fundamental 1 x := by
  let f := realTerm x
  have S := realTerm_hasSum x
  have F (j : ℕ) : Summable fun n : ℕ => f (j+3*n) :=
    S.summable.comp_injective (fun a b hab => by omega)
  have Q (j : ℕ) : Summable fun n => initial j*term j x n :=
    (F j).congr fun n => realTerm_subseries x j n
  have P := (Nat.divModEquiv 3).symm.hasSum_iff.mpr S
  have h := P.prod_fiberwise fun n => hasSum_fintype (fun j => f ((Nat.divModEquiv 3).symm (n,j)))
  have e (n : ℕ) : (∑ j : Fin 3, f ((Nat.divModEquiv 3).symm (n,j))) =
      initial 0*term 0 x n+initial 1*term 1 x n := by
    rw [Fin.sum_univ_three]
    simp only [Nat.divModEquiv_symm_apply,Fin.val_zero,Fin.val_one,Fin.val_two]
    rw [show n*3+0 = 0+3*n by omega,show n*3+1 = 1+3*n by omega,show n*3+2 = 2+3*n by omega]
    simp only [f,realTerm_mod_two,add_zero]
    rw [realTerm_subseries,realTerm_subseries]
  have a : HasSum (fun n => initial 0*term 0 x n+initial 1*term 1 x n) (rayValue x) :=
    h.congr_fun (fun n => (e n).symm)
  rw [← a.tsum_eq,(Q 0).tsum_add (Q 1),tsum_mul_left,tsum_mul_left,fundamental,fundamental]

theorem rayValue_probe_sign (i : Fin 4) :
    0 < (-1:ℝ)^(i.val+1)*rayValue (coordinate i) := by
  have p := initial_pos (j := 0) (by decide)
  have q := initial_pos (j := 1) (by decide)
  rw [rayValue_series]
  exact (show 0 < (12/25:ℝ)*initial 0+(13/20:ℝ)*initial 1 by positivity).trans
    (projection_lower p.le q.le (add_pos p q) i)

end GLZ.AirySeries
