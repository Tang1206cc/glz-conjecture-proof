module

public import GLZ.BarnesCore
public import GLZ.BetaBoundary
public import GLZ.WaveGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The meromorphic Barnes amplitudes and the original centered Beta
amplitudes have the same values at the imaginary boundary. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter GLZ.NegativeClock
open scoped Topology ComplexConjugate

private theorem betaTransform_eq_barnes_hypergeom {a Y : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : -(1/4:ℝ) < ((((a:ℂ)+1)*s)).re) :
    betaTransform (2*Y/(a+1)) (((a:ℂ)+1)*s) =
      (Real.sqrt Real.pi:ℂ)*Gamma (((a:ℂ)+1)*s+1/2)*
        Complex.regularizedHGFun 0 {1+((a:ℂ)+1)*s} (((Y:ℂ)*s)^2) := by
  let u := ((a:ℂ)+1)*s
  have p : 0 < (u+1/2:ℂ).re := by
    rw [add_re,show (1/2:ℂ).re = 1/2 by norm_num]
    linarith only [hs]
  have C : (a:ℂ)+1 ≠ 0 := by
    rw [← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  have e : ((2*Y/(a+1):ℝ):ℂ)*u = 2*(Y:ℂ)*s := by
    unfold u
    rw [ofReal_div,ofReal_mul,ofReal_ofNat,ofReal_add,ofReal_one,← mul_assoc,
      div_mul_cancel₀ _ C]
  have k := beta_cosh_integral p (2*(Y:ℂ)*s)
  unfold betaTransform
  change (∫ t in Ioo (0:ℝ) 1, Complex.cosh (((2*Y/(a+1):ℝ):ℂ)*u*(Real.sqrt t:ℂ))*
      betaDensity (u+1/2) t) = _
  rw [e]
  simpa only [show u+1/2+1/2 = 1+u by ring,
    show (2*(Y:ℂ)*s)^2/4 = ((Y:ℂ)*s)^2 by ring] using k

private theorem barnesRawWave_evaluate_strip {a Y : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : -(1/4:ℝ) < ((((a:ℂ)+1)*s)).re) :
    barnesRawWave a Y s =
      (Real.pi:ℂ)*((Y:ℂ)*s)^(2*s)*(Gamma (1+(a:ℂ)*s)/Gamma (1+s))*
        (betaTransform (2*Y/(a+1)) (((a:ℂ)+1)*s)/
          ((Real.sqrt Real.pi:ℂ)*Gamma (((a:ℂ)+1)*s+1/2)))/Complex.sin ((Real.pi:ℂ)*s) := by
  have h : 0 < ((((a:ℂ)+1)*s+1/2:ℂ)).re := by
    rw [add_re,show (1/2:ℂ).re = 1/2 by norm_num]
    linarith only [hs]
  unfold barnesRawWave
  rw [betaTransform_eq_barnes_hypergeom ha hs,mul_div_cancel_left₀ _
    (mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Gamma_ne_zero_of_re_pos h)),
    add_comm (1:ℂ) (a:ℂ)]

private theorem differentiableAt_gamma_affine {s : ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableAt ℂ f s) (hr : 0 < (f s).re) : DifferentiableAt ℂ (Gamma ∘ f) s :=
  (Complex.differentiableAt_Gamma _ (fun n e => by
    rw [e,neg_re,natCast_re] at hr
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hr)).comp s hf

theorem barnesRawWave_differentiableAt_imaginary {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {s : ℂ}
    (hs : s.re = 0) (hi : s.im ≠ 0) :
    DifferentiableAt ℂ (barnesRawWave a Y) s := by
  let B := (a:ℂ)+1
  let A (v : ℂ) := (Real.pi:ℂ)*((Y:ℂ)*v)^(2*v)
  let U (v : ℂ) := B*v
  let G (v : ℂ) := Gamma (1+(a:ℂ)*v)/Gamma (1+v)
  let M (v : ℂ) := betaTransform (2*Y/(a+1)) (U v)
  let J (v : ℂ) := (Real.sqrt Real.pi:ℂ)*Gamma (U v+1/2)
  let E (v : ℂ) := A v*G v*(M v/J v)/Complex.sin ((Real.pi:ℂ)*v)
  have H : (U s).re = 0 := by unfold U B; simp only [add_mul,add_re,mul_re,ofReal_re,ofReal_im,hs,
    zero_mul,mul_zero,sub_zero,one_mul,add_zero]
  have u : DifferentiableAt ℂ U s := by unfold U; fun_prop
  have hn : ((Y:ℂ)*s).im ≠ 0 := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_ne_zero hY.ne' hi
  have aD : DifferentiableAt ℂ A s := by
    unfold A
    exact ((show DifferentiableAt ℂ (fun v : ℂ => (Y:ℂ)*v) s by fun_prop).cpow
      (by fun_prop) (mem_slitPlane_iff.mpr (Or.inr hn))).const_mul _
  have gp : 0 < (1+(a:ℂ)*s).re := by
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,hs,mul_zero,zero_mul,sub_zero,add_zero,
      zero_lt_one]
  have gq : 0 < (1+s).re := by simp only [add_re,one_re,hs,add_zero,zero_lt_one]
  have gD : DifferentiableAt ℂ G s := by
    unfold G
    have L : DifferentiableAt ℂ (fun v : ℂ => Gamma (1+(a:ℂ)*v)) s :=
      differentiableAt_gamma_affine (f := fun v => 1+(a:ℂ)*v) (by fun_prop) gp
    have R : DifferentiableAt ℂ (fun v : ℂ => Gamma (1+v)) s :=
      differentiableAt_gamma_affine (f := fun v => 1+v) (by fun_prop) gq
    exact L.div R (Gamma_ne_zero_of_re_pos gq)
  have h : -(1/4:ℝ) < (U s).re := by rw [H]; norm_num
  have mD : DifferentiableAt ℂ M s :=
    (betaTransform_differentiableAt_strip _ h).comp s u
  have jp : 0 < (U s+1/2:ℂ).re := by
    rw [add_re,H,zero_add,show (1/2:ℂ).re = 1/2 by norm_num]
    norm_num
  have jD : DifferentiableAt ℂ J s :=
    (differentiableAt_gamma_affine (u.add_const _) jp).const_mul _
  have jn : J s ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
    (Gamma_ne_zero_of_re_pos jp)
  have eD : DifferentiableAt ℂ E s := ((aD.mul gD).mul (mD.div jD jn)).div
    (by fun_prop) (sin_pi_mul_ne_of_im hi)
  refine eD.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt (continuous_re.continuousAt.comp u.continuousAt) h] with v hv
  exact barnesRawWave_evaluate_strip ha hv

theorem barnesRawWave_conj {a Y : ℝ} (hY : 0 < Y) {s : ℂ} (hs : s.im ≠ 0) :
    barnesRawWave a Y (conj s) = conj (barnesRawWave a Y s) := by
  have p : ((Y:ℂ)*s).arg ≠ Real.pi := (arg_lt_pi_iff.mpr (Or.inr
    (by simpa only [mul_im,ofReal_im,ofReal_re,zero_mul,add_zero] using mul_ne_zero hY.ne' hs))).ne
  have H (z u : ℂ) : Complex.regularizedHGFun 0 {conj u} (conj z) =
      conj (Complex.regularizedHGFun 0 {u} z) := by
    simp only [regularized_zero_one_eq,conj_tsum]
    apply tsum_congr
    intro n
    simp only [map_div₀,map_mul,map_pow,map_natCast,← Gamma_conj,map_add]
  unfold barnesRawWave
  rw [show (Y:ℂ)*conj s = conj ((Y:ℂ)*s) by simp,
    conj_cpow _ _ p,show conj (2*conj s) = 2*s by simp [map_ofNat],
    show (1+(a:ℂ)*conj s) = conj (1+(a:ℂ)*s) by simp,
    show (1+conj s) = conj (1+s) by simp,
    show (1+(1+(a:ℂ))*conj s) = conj (1+(1+(a:ℂ))*s) by simp,
    show (conj ((Y:ℂ)*s))^2 = conj (((Y:ℂ)*s)^2) by simp,
    show (Real.pi:ℂ)*conj s = conj ((Real.pi:ℂ)*s) by simp,H,Gamma_conj,Gamma_conj,Complex.sin_conj]
  simp only [map_mul,map_div₀,conj_ofReal]

theorem barnesRawWave_eq_interpolatedAmplitude {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hn : s ≠ 0) :
    barnesRawWave a (Real.sqrt (a*r)) s =
      (Real.pi:ℂ)*interpolatedAmplitude a r s/Complex.sin ((Real.pi:ℂ)*s) := by
  let Y := Real.sqrt (a*r)
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ha hr)
  have eq : ((Y:ℂ)*s)^(2*s) = ((a*r:ℝ):ℂ)^s*s^(2*s) := by
    rw [show ((Y:ℂ)*s)^(2*s) = (Y:ℂ)^(2*s)*s^(2*s) by
      apply Complex.mul_cpow
      simpa only [arg_ofReal_of_nonneg yp.le,zero_add] using s.arg_mem_Ioc]
    have E : (Y:ℂ)^2 = ((a*r:ℝ):ℂ) := by
      rw [← ofReal_pow]
      exact congrArg Complex.ofReal (Real.sq_sqrt (mul_nonneg ha.le hr.le))
    have q : (Y:ℂ).arg+(Y:ℂ).arg ∈ Ioc (-Real.pi) Real.pi := by
      simp [arg_ofReal_of_nonneg yp.le,Real.pi_pos,Real.pi_pos.le]
    rw [← E,pow_two,Complex.mul_cpow q,← Complex.cpow_add _ _ (ofReal_ne_zero.mpr yp.ne'),
      show (2:ℂ)*s = s+s by ring]
  unfold barnesRawWave interpolatedAmplitude
  rw [show (Real.sqrt (a*r):ℂ) = (Y:ℂ) by rfl,eq,
    show ((Y:ℂ)*s)^2 = ((a*r:ℝ):ℂ)*s^2 by
      rw [mul_pow,← ofReal_pow,show Y^2 = a*r from Real.sq_sqrt (mul_nonneg ha.le hr.le)]]
  simp only [add_comm (1:ℂ) (a:ℂ)]
  ring

theorem barnesRawWave_eq_closedCenteredCoeff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℂ}
    (hs : s.re = 0) (hi : s.im ≠ 0) :
    barnesRawWave a (Real.sqrt (a*r)) s =
      (Real.pi:ℂ)*Complex.exp ((clock a r:ℂ)*s+(betaConstantLog a:ℂ))*
        closedCenteredCoeff a r s/Complex.sin ((Real.pi:ℂ)*s) := by
  let F := barnesRawWave a (Real.sqrt (a*r))
  let G (w : ℂ) := (Real.pi:ℂ)*Complex.exp ((clock a r:ℂ)*w+(betaConstantLog a:ℂ))*
    closedCenteredCoeff a r w/Complex.sin ((Real.pi:ℂ)*w)
  have hn : s ≠ 0 := fun e => hi (by rw [e,zero_im])
  have cF := (barnesRawWave_differentiableAt_imaginary ha (Real.sqrt_pos.mpr (mul_pos ha hr)) hs hi).continuousAt
  have cG : ContinuousAt G s := by
    unfold G
    exact (((show ContinuousAt (fun w : ℂ => (Real.pi:ℂ)*Complex.exp
      ((clock a r:ℂ)*w+(betaConstantLog a:ℂ))) s by fun_prop).mul
      (closedCenteredCoeff_differentiableAt ha r hs.ge hn).continuousAt).div
      (by fun_prop) (sin_pi_mul_ne_of_im hi))
  let v (n : ℕ) := s+((((n:ℝ)+1)⁻¹:ℝ):ℂ)
  have R (n : ℕ) : 0 < (v n).re := by simp only [v,add_re,ofReal_re,hs,zero_add]; positivity
  have L₀ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have L : Tendsto v atTop (𝓝 s) := by
    have h := (continuous_ofReal.tendsto (0:ℝ)).comp L₀
    simpa only [v,Function.comp_def,ofReal_zero,add_zero] using
      ((tendsto_const_nhds (x := s)).add h)
  change F s = G s
  refine tendsto_nhds_unique_of_eventuallyEq (cF.tendsto.comp L) (cG.tendsto.comp L) ?_
  filter_upwards with n
  have wn : v n ≠ 0 := fun e => (R n).ne' (by rw [e,zero_re])
  change F (v n) = G (v n)
  unfold F G
  rw [barnesRawWave_eq_interpolatedAmplitude ha hr wn,interpolatedAmplitude_centered_beta ha hr (R n),
    closedCenteredCoeff_eq ha (R n),centeredCoeff,Complex.exp_add]
  ring

end GLZ.WaveNodes
