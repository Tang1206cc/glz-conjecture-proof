module

public import GLZ.ExteriorIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The imaginary argument pairs the two Gamma kernels by conjugation.
In the exterior convergence disk this gives an exact real projection of a
single complex moment. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set MeasureTheory Metric
open scoped ComplexConjugate

noncomputable def geometricMean (p : ℝ×ℝ) : ℝ :=
  Real.sqrt p.1*Real.sqrt p.2

noncomputable def imaginaryMomentDensity (A B : ℝ) (d e : ℕ) (b : ℝ) (p : ℝ×ℝ) : ℂ :=
  (nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
    doubleKernel A B p.1 p.2 (((b*geometricMean p:ℝ):ℂ)*I)

noncomputable def imaginaryMoment (A B : ℝ) (d e : ℕ) (b : ℝ) : ℂ :=
  ∫ p, imaginaryMomentDensity A B d e b p ∂positiveVolume.prod positiveVolume

theorem gammaMomentDensity_measurable (A B : ℝ) (d e : ℕ) {z : ℝ×ℝ → ℂ} (X : Measurable z) :
    Measurable (fun p : ℝ×ℝ => (nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
      doubleKernel A B p.1 p.2 (z p)) := by
  have G {f : ℝ×ℝ → ℝ} (hf : Measurable f) {v : ℝ×ℝ → ℂ} (hv : Measurable v) :
      Measurable (fun p => gammaFactor (f p) (v p)) := by
    unfold gammaFactor
    have h : Measurable (fun p => (Real.log (f p):ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp hf)
    have g : Continuous (fun s : ℂ => (Gamma s)⁻¹) :=
      Complex.differentiable_one_div_Gamma.continuous
    exact (Complex.continuous_exp.measurable.comp (h.neg.mul hv)).mul
      (g.measurable.comp (measurable_const.sub hv))
  unfold doubleKernel
  apply Measurable.mul ?_ ((G measurable_fst (X.const_mul _)).mul (G measurable_snd (X.const_mul _).neg))
  apply Measurable.mul
  · exact ((nodeWeight_continuous d).measurable.comp measurable_fst).mul
      ((nodeWeight_continuous d).measurable.comp measurable_snd)
  · unfold geometricMean
    fun_prop

theorem imaginaryMomentDensity_measurable (A B : ℝ) (d e : ℕ) (b : ℝ) :
    Measurable (imaginaryMomentDensity A B d e b) := by
  apply gammaMomentDensity_measurable
  unfold geometricMean
  fun_prop

private noncomputable def radialDensity (d e : ℕ) (D t : ℝ) : ℝ :=
  t^d*(Real.sqrt t)^e*Real.exp (-D*t)

private theorem radial_density_int (d e : ℕ) {D : ℝ} (hD : 0 < D) :
    Integrable (radialDensity d e D) positiveVolume := by
  have h := GLZ.GammaLaplace.gamma_majorant (m := (d:ℝ)+(1/2)*(e:ℝ)+1) (by positivity) hD
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t (ht : 0 < t)
  simp only [add_sub_cancel_right,Real.rpow_add ht,Real.rpow_natCast,
    Real.rpow_mul_natCast ht.le,← Real.sqrt_eq_rpow,radialDensity]

theorem gammaMomentDensity_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hs : kernelRate A B (2*b) < 1) (d e : ℕ) {z : ℝ×ℝ → ℂ} (hz : Measurable z)
    (hnorm : ∀ p : ℝ×ℝ, 0 < p.1 → 0 < p.2 → ‖z p‖ = b*geometricMean p) :
    Integrable (fun p : ℝ×ℝ => (nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
      doubleKernel A B p.1 p.2 (z p)) (positiveVolume.prod positiveVolume) := by
  let s := 2*b
  let Q := kernelRate A B s
  obtain ⟨C,Cp,Cg⟩ := doubleKernel_circle_bound
  have q0 : 0 < 1-Q := sub_pos.mpr hs
  have intM : Integrable (fun p : ℝ×ℝ => C*(radialDensity d e (1-Q) p.1*
      radialDensity d e (1-Q) p.2)) (positiveVolume.prod positiveVolume) :=
    ((radial_density_int d e q0).mul_prod (radial_density_int d e q0)).const_mul C
  apply intM.mono' (gammaMomentDensity_measurable A B d e hz).aestronglyMeasurable
  filter_upwards [ae_positive_pair] with p hp
  let x := Real.sqrt p.1
  let y := Real.sqrt p.2
  let R := s*x*y
  have xp : 0 < x := Real.sqrt_pos.mpr hp.1
  have yp : 0 < y := Real.sqrt_pos.mpr hp.2
  have sp : 0 < s := by dsimp [s]; positivity
  have x2 : x^2 = p.1 := Real.sq_sqrt hp.1.le
  have y2 : y^2 = p.2 := Real.sq_sqrt hp.2.le
  let H := doubleKernel A B p.1 p.2
  have B : ∀ w ∈ frontier (ball (0:ℂ) R), ‖H w‖ ≤ C*Real.exp (Q*(p.1+p.2)) := by
    intro w hw
    have h := frontier_ball_subset_sphere hw
    rw [mem_sphere,dist_zero_right] at h
    simpa only [x2,y2] using Cg hA hB sp xp yp h
  have hn : ‖z p‖ = b*(x*y) := hnorm p hp.1 hp.2
  have hC : ‖H (z p)‖ ≤ C*Real.exp (Q*(p.1+p.2)) := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (doubleKernel_entire _ _ _ _).diffContOnCl B
    apply subset_closure
    rw [mem_ball,dist_zero_right,hn]
    dsimp [R,s]
    nlinarith [mul_pos (mul_pos hb xp) yp]
  rw [norm_mul,norm_mul,norm_mul,norm_nodeWeight hp.1,norm_nodeWeight hp.2,norm_pow,
    norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < geometricMean p from mul_pos xp yp)]
  have n : 0 ≤ p.1^d*Real.exp (-p.1)*(p.2^d*Real.exp (-p.2))*(geometricMean p)^e :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (Real.exp_pos _).le)
      (mul_nonneg (pow_nonneg hp.2.le _) (Real.exp_pos _).le)) (pow_nonneg (mul_pos xp yp).le _)
  refine (mul_le_mul_of_nonneg_left hC n).trans_eq ?_
  unfold radialDensity geometricMean
  rw [mul_add Q,Real.exp_add (Q*p.1) (Q*p.2),mul_pow,
    show -(1-Q)*p.1 = -p.1+Q*p.1 by ring,show -(1-Q)*p.2 = -p.2+Q*p.2 by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem imaginaryMomentDensity_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hs : kernelRate A B (2*b) < 1) (d e : ℕ) :
    Integrable (imaginaryMomentDensity A B d e b) (positiveVolume.prod positiveVolume) := by
  apply gammaMomentDensity_integrable hA hB hb hs d e
  · unfold geometricMean
    fun_prop
  · intro p p₁ p₂
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (by
      unfold geometricMean
      positivity)]

private theorem doubleKernel_conjugate (A B X Y : ℝ) (z : ℂ) :
    doubleKernel A B X Y (conj z) = conj (doubleKernel A B X Y z) := by
  simp only [doubleKernel,gammaFactor,map_mul,map_neg,map_inv₀,map_sub,map_one,
    conj_ofReal,← Complex.exp_conj,← Complex.Gamma_conj]

private theorem nodeWeight_conjugate (d : ℕ) (t : ℝ) : conj (nodeWeight d t) = nodeWeight d t := by
  simp only [nodeWeight,map_mul,map_pow,← Complex.exp_conj,map_neg,conj_ofReal]

private theorem exterior_projection_density (A B : ℝ) (d e : ℕ) (b : ℝ) (p : ℝ×ℝ) :
    (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument ((b:ℂ)*I) p)^e*
      ((doubleKernel A B p.1 p.2 (exteriorArgument ((b:ℂ)*I) p)+
        (-1:ℂ)^e*doubleKernel A B p.1 p.2 (-exteriorArgument ((b:ℂ)*I) p))/2) =
    (b:ℂ)^e*((I^e*imaginaryMomentDensity A B d e b p).re:ℂ) := by
  let z := (((b*geometricMean p:ℝ):ℂ)*I)
  have E : exteriorArgument ((b:ℂ)*I) p = z := by
    unfold exteriorArgument z geometricMean
    push_cast
    ring
  have Z : conj z = -z := by simp only [z,map_mul,conj_ofReal,conj_I,mul_neg]
  have H := doubleKernel_conjugate A B p.1 p.2 z
  rw [Z] at H
  have K : (conj I)^e = (-1:ℂ)^e*I^e := by
    rw [conj_I,show -I = (-1:ℂ)*I by ring,mul_pow]
  rw [E,Complex.re_eq_add_conj]
  unfold imaginaryMomentDensity
  change _ = (b:ℂ)^e*((I^e*((nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
    doubleKernel A B p.1 p.2 z)+conj (I^e*((nodeWeight d p.1*nodeWeight d p.2)*(geometricMean p:ℂ)^e*
    doubleKernel A B p.1 p.2 z)))/2)
  simp only [H,map_mul,map_pow,nodeWeight_conjugate,K,conj_ofReal]
  dsimp only [z]
  simp only [ofReal_mul,mul_pow]
  ring

theorem exteriorIntegral_imaginary {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hq : kernelRate (a-1) (1-a⁻¹) (2*b) < 1) (d e : ℕ) :
    exteriorIntegral a d e ((b:ℂ)*I) = (b:ℂ)^e*((I^e*imaginaryMoment (a-1) (1-a⁻¹) d e b).re:ℂ) := by
  let A := a-1
  let B := 1-a⁻¹
  let F := imaginaryMomentDensity A B d e b
  have Ap : 0 < A := by dsimp [A]; linarith
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have Fint := (imaginaryMomentDensity_integrable Ap Bp hb hq d e).const_mul (I^e)
  unfold exteriorIntegral
  calc
    _ = ∫ p, (b:ℂ)^e*(RCLike.re (K := ℂ) (I^e*F p):ℂ) ∂positiveVolume.prod positiveVolume :=
      integral_congr_ae (ae_of_all _ (exterior_projection_density A B d e b))
    _ = _ := by
      have h : (∫ p, (RCLike.re (K := ℂ) (I^e*F p):ℂ) ∂positiveVolume.prod positiveVolume) =
          Complex.ofReal (∫ p, RCLike.re (K := ℂ) (I^e*F p) ∂positiveVolume.prod positiveVolume) :=
        integral_ofReal (𝕜 := ℂ)
      rw [integral_const_mul,h,integral_re Fint,integral_const_mul]
      rfl

end GLZ.ExteriorGamma
