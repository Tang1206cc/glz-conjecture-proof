module

public import GLZ.BetaGeometry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! In the closed right half-plane the centered Beta integrand is
dominated by the fixed arcsine density. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped Topology

private noncomputable def betaProfile (g t : ℝ) : ℝ :=
  g*Real.sqrt t+Real.log (1-t)-betaPeak g

private theorem profile_nonpos (g : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    betaProfile g t ≤ 0 := by
  have S := Real.sq_sqrt ht.1.le
  have h := betaPeak_majorizes (g := g) (z := Real.sqrt t) (by rw [S]; exact ht.2)
  rw [S] at h
  exact sub_nonpos.mpr h

private theorem peak_neg (g : ℝ) : betaPeak (-g) = betaPeak g := by
  dsimp only [betaPeak]
  rw [neg_sq]

private noncomputable def betaVolume : Measure ℝ := volume.restrict (Ioo 0 1)

private noncomputable def baseBeta : ℝ → ℂ := betaDensity (1/2)

private theorem base_integrable : Integrable baseBeta betaVolume :=
  (Complex.betaIntegral_convergent (by norm_num : 0 < (1/2:ℂ).re)
    (by norm_num : 0 < (1/2:ℂ).re)).1.mono_set Ioo_subset_Ioc_self

private theorem base_eq {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    baseBeta t = Complex.ofReal (t^(-(1/2):ℝ)*(1-t)^(-(1/2):ℝ)) := by
  rw [baseBeta,betaDensity,show (1/2:ℂ)-1 = ((-(1/2:ℝ):ℝ):ℂ) by norm_num,← ofReal_one,
    ← ofReal_sub,← Complex.ofReal_cpow ht.1.le,← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),← ofReal_mul]

private theorem base_integral_norm : (∫ t, ‖baseBeta t‖ ∂betaVolume) = Real.pi := by
  have B := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by norm_num : 0 < (1/2:ℂ).re) (by norm_num : 0 < (1/2:ℂ).re)
  rw [show (1/2:ℂ)+1/2 = 1 by norm_num,Gamma_one,one_mul,Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo] at B
  have P : Gamma (1/2) = (Real.sqrt Real.pi:ℂ) := by
    rw [Complex.Gamma_one_half_eq,Real.sqrt_eq_rpow]
    simpa only [ofReal_div,ofReal_one,ofReal_ofNat] using
      (Complex.ofReal_cpow Real.pi_pos.le (1/2:ℝ)).symm
  rw [P,← ofReal_mul,← pow_two,Real.sq_sqrt Real.pi_pos.le] at B
  have H : (∫ t, baseBeta t ∂betaVolume) = (Real.pi:ℂ) := B.symm
  calc
    _ = ∫ t, (baseBeta t).re ∂betaVolume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)] with t ht
      rw [base_eq ht,norm_real,Real.norm_eq_abs,ofReal_re,abs_of_nonneg]
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
    _ = Real.pi := by
      change (∫ t, RCLike.re (K := ℂ) (baseBeta t) ∂betaVolume) = Real.pi
      rw [integral_re base_integrable,H]
      rfl

private noncomputable def betaBranch (g : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  baseBeta t*Complex.exp ((betaProfile g t:ℂ)*u)

private theorem betaProfile_measurable (g : ℝ) : Measurable (betaProfile g) := by
  unfold betaProfile
  exact ((Real.continuous_sqrt.measurable.const_mul _).add
    (Real.measurable_log.comp (measurable_const.sub measurable_id))).sub_const _

private theorem betaBranch_measurable (g : ℝ) (u : ℂ) : Measurable (betaBranch g u) := by
  have b : Measurable baseBeta := by unfold baseBeta betaDensity; fun_prop
  exact b.mul (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (betaProfile_measurable g)).mul_const u))

private theorem norm_betaBranch_le (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ‖betaBranch g u t‖ ≤ ‖baseBeta t‖ := by
  rw [betaBranch,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (profile_nonpos g ht) hu))

private theorem betaBranch_integrable (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re) :
    Integrable (betaBranch g u) betaVolume := by
  apply base_integrable.norm.mono' (betaBranch_measurable g u).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)]
    with t ht using norm_betaBranch_le g hu ht

private theorem centered_eq_branches (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re) :
    centeredBeta g u = ((∫ t, betaBranch g u t ∂betaVolume)+
      (∫ t, betaBranch (-g) u t ∂betaVolume))/2 := by
  rw [centeredBeta,betaTransform,← integral_const_mul,← integral_add
    (betaBranch_integrable g hu) (betaBranch_integrable (-g) hu),← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)] with t ht
  have h : 0 < 1-t := sub_pos.mpr ht.2
  have hn : (1-(t:ℂ)) ≠ 0 := by rw [← ofReal_one,← ofReal_sub]; exact ofReal_ne_zero.mpr h.ne'
  have e : (1-(t:ℂ))^u = Complex.exp ((Real.log (1-t):ℂ)*u) := by
    rw [cpow_def_of_ne_zero hn,← ofReal_one,← ofReal_sub,← ofReal_log h.le]
  have D : betaDensity (u+1/2) t = baseBeta t*Complex.exp ((Real.log (1-t):ℂ)*u) := by
    rw [baseBeta,betaDensity,betaDensity,show u+1/2-1 = ((1/2:ℂ)-1)+u by ring,cpow_add _ _ hn,e,mul_assoc]
  rw [D,Complex.cosh]
  unfold betaBranch betaProfile
  simp only [peak_neg,ofReal_neg,ofReal_sub,ofReal_add,ofReal_mul,add_mul,sub_mul,
    Complex.exp_sub,Complex.exp_add,neg_mul,Complex.exp_neg]
  ring_nf

/-- Uniform bound for the centered transform, including the imaginary axis. -/
theorem norm_centeredBeta_le (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re) :
    ‖centeredBeta g u‖ ≤ Real.pi := by
  have B (b : ℝ) : ‖∫ t, betaBranch b u t ∂betaVolume‖ ≤ Real.pi := calc
    _ ≤ ∫ t, ‖betaBranch b u t‖ ∂betaVolume := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖baseBeta t‖ ∂betaVolume := by
      apply integral_mono_ae (betaBranch_integrable b hu).norm base_integrable.norm
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)]
        with t ht using norm_betaBranch_le b hu ht
    _ = _ := base_integral_norm
  rw [centered_eq_branches g hu,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [norm_add_le (∫ t, betaBranch g u t ∂betaVolume)
    (∫ t, betaBranch (-g) u t ∂betaVolume),B g,B (-g)]

private noncomputable def betaBranchDerivative (g : ℝ) (u : ℂ) (t : ℝ) : ℂ :=
  betaBranch g u t*(betaProfile g t:ℂ)

private theorem betaBranch_hasDerivAt (g : ℝ) (u : ℂ) (t : ℝ) :
    HasDerivAt (fun v => betaBranch g v t) (betaBranchDerivative g u t) u := by
  have h := (((hasDerivAt_id u).const_mul (betaProfile g t:ℂ)).cexp).const_mul (baseBeta t)
  simpa only [betaBranch,betaBranchDerivative,id_eq,mul_one,mul_assoc] using h

private theorem betaBranch_derivative_bound (g : ℝ) {m : ℝ} (hm : 0 < m)
    {u : ℂ} (hu : m ≤ u.re) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖betaBranchDerivative g u t‖ ≤ m⁻¹*‖baseBeta t‖ := by
  let L := betaProfile g t
  have hL : L ≤ 0 := profile_nonpos g ht
  have E : Real.exp (L*u.re) ≤ Real.exp (L*m) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu hL)
  have T : (-L)*Real.exp (L*m) ≤ m⁻¹ := by
    have Z : (m*(-L))*Real.exp (-(m*(-L))) ≤ 1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (m*(-L))]
    rw [← one_div]
    apply (le_div_iff₀ hm).mpr
    rw [show L*m = -(m*(-L)) by ring]
    calc
      _ = m*(-L)*Real.exp (-(m*(-L))) := by ring
      _ ≤ _ := Z
  rw [betaBranchDerivative,betaBranch,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,norm_exp,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_of_nonpos hL]
  change ‖baseBeta t‖*Real.exp (L*u.re)*(-L) ≤ m⁻¹*‖baseBeta t‖
  calc
    _ = (Real.exp (L*u.re)*(-L))*‖baseBeta t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right E (neg_nonneg.mpr hL)).trans
        (by simpa only [mul_comm] using T)) (norm_nonneg _)

private theorem betaBranch_integral_differentiable (g : ℝ) {u : ℂ} (hu : 0 < u.re) :
    DifferentiableAt ℂ (fun v => ∫ t, betaBranch g v t ∂betaVolume) u := by
  let m := u.re/2
  let s := {z : ℂ | m < z.re}
  have hm : 0 < m := by dsimp [m]; positivity
  have U : s ∈ 𝓝 u := (isOpen_re_gt m).mem_nhds (by dsimp [s,m]; linarith)
  have M (v : ℂ) : AEStronglyMeasurable (betaBranchDerivative g v) betaVolume :=
    ((betaBranch_measurable g v).mul
      (Complex.continuous_ofReal.measurable.comp (betaProfile_measurable g))).aestronglyMeasurable
  have B : ∀ᵐ t ∂betaVolume, ∀ v ∈ s,
      ‖betaBranchDerivative g v t‖ ≤ m⁻¹*‖baseBeta t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := volume) (s := Ioo (0:ℝ) 1)] with t ht v hv
    exact betaBranch_derivative_bound g hm (le_of_lt hv) ht
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le U
    (Eventually.of_forall fun v => (betaBranch_measurable g v).aestronglyMeasurable)
    (betaBranch_integrable g hu.le) (M u) B (base_integrable.norm.const_mul _)
    (ae_of_all _ fun t v _ => betaBranch_hasDerivAt g v t)).2).differentiableAt

theorem centeredBeta_differentiableOn (g : ℝ) :
    DifferentiableOn ℂ (centeredBeta g) {u | 0 < u.re} := by
  apply DifferentiableOn.congr (f := fun u =>
    ((∫ t, betaBranch g u t ∂betaVolume)+(∫ t, betaBranch (-g) u t ∂betaVolume))/2)
  · intro u hu
    have hp : 0 < u.re := hu
    exact (((betaBranch_integral_differentiable g hp).add
      (betaBranch_integral_differentiable (-g) hp)).div_const _).differentiableWithinAt
  · intro u hu
    exact centered_eq_branches g (show 0 < u.re from hu).le

private theorem sineSquare_image :
    (fun x => (Real.sin x)^2) '' Ioo (0:ℝ) (Real.pi/2) = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    have sp := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
    have cp := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
    exact ⟨sq_pos_of_pos sp,by nlinarith [Real.sin_sq_add_cos_sq x,sq_pos_of_pos cp]⟩
  · intro ht
    have p := Real.sqrt_pos.mpr ht.1
    have u : Real.sqrt t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using ht.2)
    refine ⟨Real.arcsin (Real.sqrt t),⟨Real.arcsin_pos.mpr p,
      Real.arcsin_lt_pi_div_two.mpr u⟩,?_⟩
    change Real.sin (Real.arcsin (Real.sqrt t))^2 = t
    rw [Real.sin_arcsin (by linarith) u.le,Real.sq_sqrt ht.1.le]

private theorem betaBranch_angular (g : ℝ) (u : ℂ) :
    (∫ t, betaBranch g u t ∂betaVolume) =
      2*(∫ x in Ioo (0:ℝ) (Real.pi/2), Complex.exp (-(angularTime g x:ℂ)*u)) := by
  let J := Ioo (0:ℝ) (Real.pi/2)
  have sp {x : ℝ} (hx : x ∈ J) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have d (x : ℝ) (_ : x ∈ J) : HasDerivWithinAt (fun y => (Real.sin y)^2)
      (2*Real.sin x*Real.cos x) J x := by
    change HasDerivWithinAt (Real.sin^2) (2*Real.sin x*Real.cos x) J x
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      ((Real.hasDerivAt_sin x).pow 2).hasDerivWithinAt (s := J)
  have h : StrictMonoOn (fun x => (Real.sin x)^2) J := by
    intro x hx y hy hxy
    exact pow_lt_pow_left₀ (Real.strictMonoOn_sin
      ⟨by linarith [hx.1,Real.pi_pos],hx.2.le⟩ ⟨by linarith [hy.1,Real.pi_pos],hy.2.le⟩ hxy)
      (sp hx).le (by decide)
  have e := integral_image_eq_integral_abs_deriv_smul (s := J)
    measurableSet_Ioo d h.injOn (betaBranch g u)
  rw [show (fun x => (Real.sin x)^2) '' J = Ioo 0 1 from sineSquare_image] at e
  rw [← integral_const_mul]
  refine e.trans (setIntegral_congr_fun measurableSet_Ioo ?_)
  intro x hx
  have S := sp hx
  have C := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have T : (Real.sin x)^2 ∈ Ioo (0:ℝ) 1 := by
    rw [← sineSquare_image]
    exact mem_image_of_mem _ hx
  have F : 1-(Real.sin x)^2 = (Real.cos x)^2 := by linarith [Real.sin_sq_add_cos_sq x]
  have B : baseBeta ((Real.sin x)^2) = (((Real.sin x)⁻¹*(Real.cos x)⁻¹:ℝ):ℂ) := by
    rw [base_eq T,F,Real.rpow_neg (sq_nonneg (Real.sin x)),Real.rpow_neg (sq_nonneg (Real.cos x)),
      ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_sq S.le,Real.sqrt_sq C.le]
  have P : betaProfile g ((Real.sin x)^2) = -angularTime g x := by
    rw [betaProfile,angularTime,Real.sqrt_sq S.le,F,Real.log_pow]
    push_cast
    ring
  dsimp only
  rw [abs_of_pos (by positivity : 0 < 2*Real.sin x*Real.cos x),betaBranch,B,P,ofReal_neg]
  rw [Complex.real_smul,← mul_assoc,← ofReal_mul]
  have R : 2*Real.sin x*Real.cos x*((Real.sin x)⁻¹*(Real.cos x)⁻¹)=2 := by
    field_simp [S.ne',C.ne']
  rw [R,ofReal_ofNat]

theorem angular_exp_integrable (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re) :
    IntegrableOn (fun x : ℝ => Complex.exp (-(angularTime g x:ℂ)*u))
      (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
  let s := Ioo (-(Real.pi/2)) (Real.pi/2)
  have m : Measurable (angularTime g) := by
    unfold angularTime
    exact (measurable_const.sub (Real.continuous_sin.measurable.const_mul g)).sub
      ((Real.measurable_log.comp Real.continuous_cos.measurable).const_mul 2)
  have f : Measurable (fun x : ℝ => Complex.exp (-(angularTime g x:ℂ)*u)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp m).neg.mul_const _)
  have fin : volume s ≠ ⊤ := by dsimp [s]; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  apply (integrableOn_const (C := (1:ℝ)) fin).mono' f.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo (s := s) (μ := volume)] with x hx
  have C := Real.cos_pos_of_mem_Ioo hx
  have F : 1-(Real.sin x)^2 = (Real.cos x)^2 := by linarith [Real.sin_sq_add_cos_sq x]
  have B := betaPeak_majorizes (g := g) (z := Real.sin x) (by nlinarith [sq_pos_of_pos C,F])
  rw [F,Real.log_pow] at B
  have T : 0 ≤ angularTime g x := by unfold angularTime; push_cast at B; linarith
  rw [norm_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg T hu))

/-- The centered Beta transform is the Laplace integral of the angular time. -/
theorem centeredBeta_angular (g : ℝ) {u : ℂ} (hu : 0 ≤ u.re) :
    centeredBeta g u = ∫ x in Ioo (-(Real.pi/2)) (Real.pi/2),
      Complex.exp (-(angularTime g x:ℂ)*u) := by
  let b := Real.pi/2
  let F (x : ℝ) := Complex.exp (-(angularTime g x:ℂ)*u)
  have bp : 0 < b := Real.pi_div_two_pos
  have E : (fun x => Complex.exp (-(angularTime (-g) x:ℂ)*u)) = fun x => F (-x) := by
    funext x
    have e : angularTime (-g) x = angularTime g (-x) := by
      unfold angularTime
      rw [peak_neg,Real.sin_neg,Real.cos_neg]
      ring
    rw [e]
  have represent {a b : ℝ} (h : a ≤ b) (f : ℝ → ℂ) :
      (∫ x in Ioo a b, f x) = ∫ x in a..b, f x := by
    rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]
  rw [centered_eq_branches g hu,betaBranch_angular g u,betaBranch_angular (-g) u,E]
  change (2*(∫ x in Ioo 0 b, F x)+2*(∫ x in Ioo 0 b, F (-x)))/2 =
    ∫ x in Ioo (-b) b, F x
  rw [represent bp.le,represent bp.le,represent (by linarith : -b ≤ b),
    intervalIntegral.integral_comp_neg,neg_zero]
  have int := angular_exp_integrable g hu
  have left : IntervalIntegrable F volume (-b) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -b ≤ 0)]
    exact int.mono_set fun _ h => ⟨h.1,h.2.trans bp⟩
  have right : IntervalIntegrable F volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le bp.le]
    exact int.mono_set fun _ h => ⟨(neg_lt_zero.mpr bp).trans h.1,h.2⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals left right]
  ring

end GLZ.WaveNodes
