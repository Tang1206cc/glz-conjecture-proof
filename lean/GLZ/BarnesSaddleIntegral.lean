module

public import GLZ.BesselCoshIntegral
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Barnes integral has a real saddle. Translating to the saddle
gives the exact action and a Gaussian bound throughout the right half-plane. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Filter

noncomputable def barnesCenter (B Y : ℝ) : ℝ := Real.arsinh (B/(2*Y))

noncomputable def barnesCurvature (B Y : ℝ) : ℝ := Real.sqrt (B^2+4*Y^2)

noncomputable def barnesAction (B Y u : ℝ) : ℝ :=
  barnesCurvature B Y*(Real.cosh u-1)+B*(Real.sinh u-u)

noncomputable def barnesSaddleIntegral (B Y : ℝ) (w : ℂ) : ℂ :=
  ∫ u : ℝ, Complex.exp (-w*(barnesAction B Y u:ℂ))

private theorem barnesCenter_sinh (B : ℝ) {Y : ℝ} (hY : 0 < Y) :
    2*Y*Real.sinh (barnesCenter B Y) = B := by
  rw [barnesCenter,Real.sinh_arsinh]
  field_simp [hY.ne']

theorem barnesCenter_cosh (B : ℝ) {Y : ℝ} (hY : 0 < Y) :
    2*Y*Real.cosh (barnesCenter B Y) = barnesCurvature B Y := by
  apply (sq_eq_sq₀ (mul_nonneg (by positivity) (Real.cosh_pos _).le)
    (Real.sqrt_nonneg _)).mp
  change (2*Y*Real.cosh (Real.arsinh (B/(2*Y))))^2 = (Real.sqrt (B^2+4*Y^2))^2
  rw [Real.cosh_arsinh,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp [hY.ne'] <;> ring

private theorem cosh_quadratic_lower (s u : ℝ) :
    Real.cosh s+Real.sinh s*u+u^2/2 ≤ Real.cosh (s+u) := by
  let G (x : ℝ) := Real.sinh (s+x)-x
  let F (x : ℝ) := Real.cosh (s+x)-Real.sinh s*x-x^2/2
  have dg (x : ℝ) : HasDerivAt G (Real.cosh (s+x)-1) x := by
    have a := (hasDerivAt_id x).const_add s
    have h := ((Real.hasDerivAt_sinh (s+x)).comp x a).sub (hasDerivAt_id x)
    change HasDerivAt G (Real.cosh (s+x)*1-1) x at h
    simpa only [mul_one] using h
  have m : Monotone G := monotone_of_deriv_nonneg (fun x => (dg x).differentiableAt) (fun x => by
    rw [(dg x).deriv]
    exact sub_nonneg.mpr (Real.one_le_cosh _))
  have df (x : ℝ) : HasDerivAt F (G x-G 0) x := by
    have a := (hasDerivAt_id x).const_add s
    have d := (((Real.hasDerivAt_cosh (s+x)).comp x a).sub
      ((hasDerivAt_id x).const_mul (Real.sinh s))).sub (((hasDerivAt_id x).pow 2).div_const 2)
    change HasDerivAt F _ x at d
    convert d using 1
    simp only [G,id_eq,mul_one,one_mul,add_zero,sub_zero,Nat.cast_ofNat,
      show (2-1:ℕ) = 1 by decide,pow_one]
    ring
  have c : Continuous (fun x => G x-G 0) := by unfold G; fun_prop
  have E (a b : ℝ) :
      (∫ x in a..b, G x-G 0) = F b-F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => df x) (c.intervalIntegrable a b)
  have p : F 0 ≤ F u := by
    rcases le_total 0 u with h | h
    · have b := intervalIntegral.integral_nonneg (μ := volume) h
        (fun x hx => sub_nonneg.mpr (m hx.1))
      rw [E 0 u] at b
      linarith only [b]
    · have b := intervalIntegral.integral_mono_on (μ := volume) h (c.intervalIntegrable u 0)
        (continuous_const.intervalIntegrable u 0)
        (fun x hx => sub_nonpos.mpr (m hx.2))
      simp only [E u 0,intervalIntegral.integral_const,smul_zero] at b
      linarith only [b]
  unfold F at p
  simp only [add_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero] at p
  linarith only [p]

theorem barnesAction_lower (B : ℝ) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    Y*u^2 ≤ barnesAction B Y u := by
  let s := barnesCenter B Y
  have E := cosh_quadratic_lower s u
  rw [Real.cosh_add] at E
  have h := mul_le_mul_of_nonneg_left E (show 0 ≤ 2*Y by positivity)
  have c : 2*Y*Real.cosh s = barnesCurvature B Y := barnesCenter_cosh B hY
  have d : 2*Y*Real.sinh s = B := barnesCenter_sinh B hY
  calc
    _ ≤ 2*Y*Real.cosh s*(Real.cosh u-1)+(2*Y*Real.sinh s)*(Real.sinh u-u) := by nlinarith only [h]
    _ = _ := by rw [c,d,barnesAction]

theorem norm_barnesSaddleIntegral_le (B : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun u : ℝ => Complex.exp (-w*(barnesAction B Y u:ℂ))) ∧
      ‖barnesSaddleIntegral B Y w‖ ≤ Real.sqrt (Real.pi/(Y*w.re)) := by
  let f (u : ℝ) := Complex.exp (-w*(barnesAction B Y u:ℂ))
  let g (u : ℝ) := Real.exp (-(Y*w.re)*u^2)
  have b (u : ℝ) : ‖f u‖ ≤ g u := by
    unfold f g
    rw [norm_exp,Real.exp_le_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_right (barnesAction_lower B hY u) hw.le]
  have i : Integrable g := integrable_exp_neg_mul_sq (mul_pos hY hw)
  have C : Continuous f := by unfold f barnesAction; fun_prop
  refine ⟨i.mono' C.aestronglyMeasurable (Eventually.of_forall b),?_⟩
  exact (norm_integral_le_of_norm_le i (Eventually.of_forall b)).trans_eq (integral_gaussian _)

theorem besselCoshIntegral_eq_barnes (B : ℝ) {Y : ℝ} (hY : 0 < Y) (w : ℂ) :
    besselCoshIntegral ((B:ℂ)*w) (((2*Y:ℝ):ℂ)*w) =
      Complex.exp (-((barnesCurvature B Y-B*barnesCenter B Y:ℝ):ℂ)*w)*barnesSaddleIntegral B Y w := by
  let s := barnesCenter B Y
  let A := barnesCurvature B Y
  let F := besselCoshDensity ((B:ℂ)*w) (((2*Y:ℝ):ℂ)*w)
  have k (u : ℝ) : 2*Y*Real.cosh (s+u)-B*(s+u) = (A-B*s)+barnesAction B Y u := by
    have c : 2*Y*Real.cosh s = A := barnesCenter_cosh B hY
    have d : 2*Y*Real.sinh s = B := barnesCenter_sinh B hY
    change 2*Y*Real.cosh (s+u)-B*(s+u) = (A-B*s)+(A*(Real.cosh u-1)+B*(Real.sinh u-u))
    rw [Real.cosh_add]
    linear_combination (Real.cosh u)*c+(Real.sinh u)*d
  have e (u : ℝ) : F (s+u) =
      Complex.exp (-((A-B*s:ℝ):ℂ)*w)*Complex.exp (-w*(barnesAction B Y u:ℂ)) := by
    unfold F besselCoshDensity
    rw [← Complex.exp_add]
    congr 1
    have L := congrArg Complex.ofReal (k u)
    push_cast at L ⊢
    linear_combination -w*L
  change (∫ u : ℝ, F u) = _
  rw [barnesSaddleIntegral,← integral_const_mul]
  calc
    _ = ∫ u : ℝ, F (s+u) := (integral_add_left_eq_self (μ := volume) (f := F) s).symm
    _ = _ := integral_congr_ae (Eventually.of_forall e)

end GLZ.WaveNodes
