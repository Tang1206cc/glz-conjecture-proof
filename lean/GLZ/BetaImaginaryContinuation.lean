module

public import GLZ.BetaImaginaryModes
public import GLZ.BetaPairIntegral
public import GLZ.BetaGeometric
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-! On the imaginary ray the centering height cancels from the Beta
integral. The resulting holomorphic dependence on radius identifies the
same pencil for every positive real radius. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Metric Filter GLZ.NegativeClock GLZ.Binet
open scoped Topology ENNReal

theorem clock_eq_log_betaPeak {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    clock b r = Real.log (normalizer b*r)+(b+1)*betaPeak (betaParameter b r) := by
  have e : betaParameter b r ^ 2 = 4*b*r/(1+b)^2 := by
    rw [betaParameter,div_pow,mul_pow,Real.sq_sqrt (mul_nonneg hb.le hr)]
    ring
  rw [clock,correction_closed hb hr]
  simp only [betaHeight,betaPeak,e,add_comm 1 b]

private noncomputable def complexBetaParameter (b : ℝ) (z : ℂ) : ℂ :=
  2*((b:ℂ)*z)^(1/2:ℂ)/((b:ℂ)+1)

private noncomputable def radiusLog (b : ℝ) (z : ℂ) : ℂ := Complex.log ((normalizer b:ℂ)*z)

private noncomputable def imaginaryAngularPhase (b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  radiusLog b z+((b:ℂ)+1)*(complexBetaParameter b z*(Real.sin x:ℂ)+
    ((2*Real.log (Real.cos x):ℝ):ℂ))

private noncomputable def phaseHeight (b : ℝ) (z : ℂ) : ℝ :=
  |(radiusLog b z).im|+(b+1)*|(complexBetaParameter b z).im|

private noncomputable def angularVolume : Measure ℝ :=
  volume.restrict (Ioo (-(Real.pi/2)) (Real.pi/2))

private noncomputable def imaginaryAngular (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ∫ x, Complex.exp (I*(t:ℂ)*imaginaryAngularPhase b z x) ∂angularVolume

private noncomputable def imaginaryGamma (b t : ℝ) : ℂ :=
  scaleStirling b 1 (I*(t:ℂ))*scaleStirling 1 2 (((b:ℂ)+1)*(I*(t:ℂ)))

private noncomputable def imaginaryRadiusDensity (N : ℕ) (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^N*imaginaryGamma b t*imaginaryAngular b z t*(oddDamping t:ℂ)

@[no_expose] noncomputable def imaginaryBetaIntegral (N : ℕ) (b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), imaginaryRadiusDensity N b z t

private theorem complexBetaParameter_ofReal {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    complexBetaParameter b (r:ℂ) = (betaParameter b r:ℂ) := by
  rw [complexBetaParameter,betaParameter,← ofReal_mul,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    ← ofReal_cpow (mul_nonneg hb.le hr),← Real.sqrt_eq_rpow]
  push_cast
  rw [add_comm (1:ℂ)]

private theorem radiusLog_ofReal (b : ℝ) {r : ℝ} (hr : 0 < r) :
    radiusLog b r = (Real.log (normalizer b*r):ℂ) := by
  unfold radiusLog
  rw [← ofReal_mul,← ofReal_log (show 0 ≤ normalizer b*r from (mul_pos (Real.exp_pos _) hr).le)]

private theorem imaginaryAngularPhase_ofReal {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (x : ℝ) :
    imaginaryAngularPhase b r x =
      ((clock b r-(b+1)*angularTime (betaParameter b r) x:ℝ):ℂ) := by
  rw [imaginaryAngularPhase,radiusLog_ofReal b hr,complexBetaParameter_ofReal hb hr.le,
    clock_eq_log_betaPeak hb hr.le]
  unfold angularTime
  push_cast
  ring

private theorem angular_norm_bound {b : ℝ} (hb : 0 < b) {z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) (h : phaseHeight b z ≤ Real.pi/2) (x : ℝ) :
    ‖Complex.exp (I*(t:ℂ)*imaginaryAngularPhase b z x)‖ ≤ Real.exp ((Real.pi/2)*t) := by
  have i : (imaginaryAngularPhase b z x).im =
      (radiusLog b z).im+(b+1)*(complexBetaParameter b z).im*Real.sin x := by
    unfold imaginaryAngularPhase
    simp only [add_im,mul_im,add_re,mul_re,ofReal_re,ofReal_im,one_re,one_im,
      zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    ring
  have H : |(imaginaryAngularPhase b z x).im| ≤ phaseHeight b z := by
    rw [i]
    apply (abs_add_le _ _).trans
    unfold phaseHeight
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ b+1 by positivity)]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one x))
  simp only [Complex.norm_exp,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,
    zero_mul,mul_zero,sub_zero,zero_add,one_mul,zero_sub,Real.exp_le_exp]
  have H' := (neg_le_abs _).trans (H.trans h)
  nlinarith only [mul_le_mul_of_nonneg_left H' ht]

private theorem norm_imaginaryAngular_le {b : ℝ} (hb : 0 < b) {z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) (h : phaseHeight b z ≤ Real.pi/2) :
    ‖imaginaryAngular b z t‖ ≤ Real.pi*Real.exp ((Real.pi/2)*t) := by
  let J := Ioo (-(Real.pi/2)) (Real.pi/2)
  have V : volume J = ENNReal.ofReal Real.pi := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have fin : volume J < ⊤ := by rw [V]; exact ENNReal.ofReal_lt_top
  have K := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := J) fin
    (fun x _ => angular_norm_bound hb ht h x)
  unfold imaginaryAngular angularVolume
  rw [measureReal_def,V,ENNReal.toReal_ofReal Real.pi_pos.le] at K
  simpa only [mul_comm] using K

private theorem positive_real_mul_slitPlane {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    (a:ℂ)*z ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ha hz

private theorem radiusLog_differentiableAt (b : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (radiusLog b) z :=
  (Complex.differentiableAt_log (positive_real_mul_slitPlane (Real.exp_pos _) hz)).comp z
    (by fun_prop : DifferentiableAt ℂ (fun z => (normalizer b:ℂ)*z) z)

private theorem complexBetaParameter_differentiableAt {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (complexBetaParameter b) z := by
  have p : DifferentiableAt ℂ (fun z : ℂ => (b:ℂ)*z) z := by fun_prop
  unfold complexBetaParameter
  exact ((p.cpow_const (positive_real_mul_slitPlane hb hz)).const_mul 2).div_const _

private theorem angular_differentiableAt {b : ℝ} (hb : 0 < b) {z : ℂ} {δ t : ℝ}
    (dp : 0 < δ) (ht : 0 ≤ t)
    (h : ∀ w ∈ ball z (2*δ), 0 < w.re ∧ phaseHeight b w < Real.pi/2) :
    DifferentiableAt ℂ (fun w => imaginaryAngular b w t) z := by
  have F (w : ℂ) : Measurable (fun x => Complex.exp (I*(t:ℂ)*imaginaryAngularPhase b w x)) := by
    unfold imaginaryAngularPhase
    fun_prop
  let J := Ioo (-(Real.pi/2)) (Real.pi/2)
  have i : Integrable (fun _ : ℝ => Real.exp ((Real.pi/2)*t)) angularVolume := by
    change IntegrableOn _ J
    exact integrableOn_const (Real.volume_Ioo .. ▸ ENNReal.ofReal_ne_top)
  unfold imaginaryAngular
  apply differentiableAt_integral_of_dominated_holomorphic dp
    (fun w _ => (F w).aestronglyMeasurable) _ _ i
  · apply Eventually.of_forall
    intro x w hw
    have p := (h w hw).1
    have q := (complexBetaParameter_differentiableAt hb p).mul_const (Real.sin x:ℂ)
    have d := (radiusLog_differentiableAt b p).add
      ((q.add_const ((2*Real.log (Real.cos x):ℝ):ℂ)).const_mul ((b:ℂ)+1))
    exact ((d.const_mul (I*(t:ℂ))).cexp).differentiableWithinAt
  · exact Eventually.of_forall fun x w hw => angular_norm_bound hb ht (h w hw).2.le x

theorem oddDamping_majorant {t : ℝ} (ht : 0 < t) :
    0 ≤ oddDamping t ∧
      oddDamping t*Real.exp ((Real.pi/2)*t) ≤ (1+t⁻¹)*Real.exp (-(Real.pi/2)*t) := by
  let a := 2*Real.pi*t
  have ap : 0 < a := by unfold a; positivity
  have e : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ap)
  obtain ⟨_,_,B,_⟩ := geometric_odd_bounds ap
  have q : (1-Real.exp (-a))⁻¹ ≤ 1+a⁻¹ := by
    simpa only [tsum_geometric_of_lt_one (Real.exp_pos (-a)).le e] using B
  have ta : t ≤ a := by
    unfold a
    nlinarith only [mul_pos (sub_pos.mpr Real.pi_gt_three) ht,ht]
  have q' := q.trans (add_le_add le_rfl ((inv_le_inv₀ ap ht).mpr ta))
  unfold oddDamping
  rw [show -2*Real.pi*t = -a by unfold a; ring]
  refine ⟨div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr e.le),?_⟩
  rw [div_eq_mul_inv,mul_right_comm,← Real.exp_add,
    show -Real.pi*t+Real.pi/2*t = -(Real.pi/2)*t by ring,mul_comm]
  exact mul_le_mul_of_nonneg_right q' (Real.exp_pos _).le

private theorem imaginary_scales {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    let s := I*(t:ℂ)
    s.re = 0 ∧ s ≠ 0 ∧ (((b:ℂ)+1)*s).re = 0 ∧ ((b:ℂ)+1)*s ≠ 0 := by
  let s := I*(t:ℂ)
  have p : s ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne')
  have q : (b:ℂ)+1 ≠ 0 := by
    rw [← ofReal_one,← ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  exact ⟨by simp [s,mul_re],p,by simp [s,mul_re,mul_im],mul_ne_zero q p⟩

private theorem radiusDensity_measurable (N : ℕ) {b : ℝ} (hb : 0 < b) (z : ℂ) :
    AEStronglyMeasurable (imaginaryRadiusDensity N b z) (volume.restrict (Ioi 0)) := by
  letI : SFinite angularVolume := by unfold angularVolume; infer_instance
  have B : Measurable (fun p : ℝ×ℝ => Complex.exp (I*(p.1:ℂ)*imaginaryAngularPhase b z p.2)) := by
    unfold imaginaryAngularPhase
    fun_prop
  have A : Measurable (imaginaryAngular b z) :=
    (B.stronglyMeasurable.integral_prod_right' (ν := angularVolume)).measurable
  have G : ContinuousOn (imaginaryGamma b) (Ioi 0) := by
    intro t (ht : 0 < t)
    obtain ⟨p,pn,q,qn⟩ := imaginary_scales hb ht
    have c := ContinuousAt.comp (f := fun t : ℝ => I*(t:ℂ))
      (differentiableAt_scaleStirling hb one_pos p.ge pn).continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ => I*(t:ℂ)) t)
    have d := ContinuousAt.comp (f := fun t : ℝ => ((b:ℂ)+1)*(I*(t:ℂ)))
      (differentiableAt_scaleStirling one_pos (by norm_num : (0:ℝ) < 2) q.ge qn).continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ => ((b:ℂ)+1)*(I*(t:ℂ))) t)
    exact (c.mul d).continuousWithinAt
  have W : Measurable (fun t => (oddDamping t:ℂ)) := by unfold oddDamping; fun_prop
  exact ((((continuous_ofReal.pow N).aestronglyMeasurable).mul
    (G.aestronglyMeasurable measurableSet_Ioi)).mul A.aestronglyMeasurable).mul W.aestronglyMeasurable

private theorem phaseHeight_continuousAt {b : ℝ} (hb : 0 < b) {z : ℂ} (rz : 0 < z.re) :
    ContinuousAt (phaseHeight b) z := by
  have C := (continuous_im.continuousAt.comp (radiusLog_differentiableAt b rz).continuousAt).abs
  have D := (continuous_im.continuousAt.comp (complexBetaParameter_differentiableAt hb rz).continuousAt).abs
  exact C.add (D.const_mul (b+1))

private theorem imaginaryBetaIntegral_differentiableAt {N : ℕ} (hN : 0 < N) {b : ℝ}
    (hb : 0 < b) {z : ℂ} (rz : 0 < z.re) (T : phaseHeight b z < Real.pi/2) :
    DifferentiableAt ℂ (imaginaryBetaIntegral N b) z := by
  have C := phaseHeight_continuousAt hb rz
  have H : ∀ᶠ w in 𝓝 z, 0 < w.re ∧ phaseHeight b w < Real.pi/2 :=
    (continuousAt_const.eventually_lt continuous_re.continuousAt rz).and
      (C.eventually_lt continuousAt_const T)
  have nb : {w : ℂ | 0 < w.re ∧ phaseHeight b w < Real.pi/2} ∈ 𝓝 z := H
  obtain ⟨D,dp,sub⟩ := Metric.mem_nhds_iff.mp nb
  let δ := D/2
  have dp' : 0 < δ := half_pos dp
  have U : ∀ w ∈ ball z (2*δ), 0 < w.re ∧ phaseHeight b w < Real.pi/2 := by
    have e : 2*δ = D := by unfold δ; ring
    rw [e]
    exact sub
  let C₀ := Real.exp (betaGammaBound b)*Real.pi
  let B (t : ℝ) := C₀*((t^N+t^(N-1))*Real.exp (-(Real.pi/2)*t))
  have ib : IntegrableOn B (Ioi 0) := by
    have aa (n : ℕ) : IntegrableOn (fun t : ℝ => t^n*Real.exp (-(Real.pi/2)*t)) (Ioi 0) := by
      simpa only [IntegrableOn,add_sub_cancel_right,Real.rpow_natCast] using
        GammaLaplace.gamma_majorant (by positivity : 0 < (n:ℝ)+1) Real.pi_div_two_pos
    unfold B
    simpa only [IntegrableOn,Pi.add_apply,add_mul] using ((aa N).add (aa (N-1))).const_mul C₀
  unfold imaginaryBetaIntegral
  apply differentiableAt_integral_of_dominated_holomorphic dp'
    (fun w _ => radiusDensity_measurable N hb w) _ _ ib
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht w hw
    obtain ⟨ε,ep,br⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have V (v : ℂ) (hv : v ∈ ball w (2*(ε/2))) : 0 < v.re ∧ phaseHeight b v < Real.pi/2 := by
      apply U v
      apply br
      simpa only [show 2*(ε/2) = ε by ring] using hv
    have M := angular_differentiableAt hb (half_pos ep) ht.le V
    exact ((M.const_mul ((t:ℂ)^N*imaginaryGamma b t)).mul_const (oddDamping t:ℂ)).differentiableWithinAt
  · filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht w hw
    have K : ‖imaginaryGamma b t‖ ≤ Real.exp (betaGammaBound b) := by
      obtain ⟨sr,sp,q,p⟩ := imaginary_scales hb ht
      unfold imaginaryGamma
      rw [norm_mul]
      refine (mul_le_mul (norm_scaleStirling_le hb one_pos sr.ge sp)
        (norm_scaleStirling_le one_pos (by norm_num : (0:ℝ) < 2) q.ge p)
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      unfold betaGammaBound
      ring
    obtain ⟨d₀,d₁⟩ := oddDamping_majorant ht
    have tN : 0 ≤ t^N := pow_nonneg (show 0 ≤ t from ht.le) _
    have E : t^N*t⁻¹ = t^(N-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ N by omega),pow_succ,mul_assoc,
        mul_inv_cancel₀ ht.ne',mul_one]
    unfold imaginaryRadiusDensity B
    rw [norm_mul,norm_mul,norm_mul,norm_pow,norm_real,norm_real,Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg d₀]
    calc
      _ ≤ t^N*Real.exp (betaGammaBound b)*(Real.pi*Real.exp ((Real.pi/2)*t))*oddDamping t :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left K tN)
          (norm_imaginaryAngular_le hb ht.le (U w hw).2.le) (norm_nonneg _)
          (mul_nonneg tN (Real.exp_pos _).le)) d₀
      _ = C₀*t^N*(oddDamping t*Real.exp ((Real.pi/2)*t)) := by unfold C₀; ring
      _ ≤ C₀*t^N*((1+t⁻¹)*Real.exp (-(Real.pi/2)*t)) :=
        mul_le_mul_of_nonneg_left d₁
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le Real.pi_pos.le) tN)
      _ = C₀*((t^N+t^N*t⁻¹)*Real.exp (-(Real.pi/2)*t)) := by ring
      _ = _ := by rw [E]

private theorem imaginaryBetaIntegral_analyticAt {N : ℕ} (hN : 0 < N) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) : AnalyticAt ℂ (imaginaryBetaIntegral N b) (r:ℂ) := by
  let D : Set ℂ := {z | 0 < z.re ∧ phaseHeight b z < Real.pi/2}
  have dOpen : IsOpen D := isOpen_iff_mem_nhds.mpr fun z hz =>
    (continuousAt_const.eventually_lt continuous_re.continuousAt (show 0 < z.re from hz.1)).and
      ((phaseHeight_continuousAt hb hz.1).eventually_lt continuousAt_const hz.2)
  have diff : DifferentiableOn ℂ (imaginaryBetaIntegral N b) D :=
    fun z hz => (imaginaryBetaIntegral_differentiableAt hN hb hz.1 hz.2).differentiableWithinAt
  have P : phaseHeight b (r:ℂ) = 0 := by
    simp only [phaseHeight,radiusLog_ofReal b hr,complexBetaParameter_ofReal hb hr.le,
      ofReal_im,abs_zero,mul_zero,add_zero]
  exact diff.analyticOnNhd dOpen _ ⟨by simpa only [ofReal_re] using hr,P.symm ▸ Real.pi_div_two_pos⟩

theorem imaginaryBetaIntegral_ofReal (N : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    imaginaryBetaIntegral N b (r:ℂ) = ∫ t in Ioi (0:ℝ), imaginaryBetaMode N b r t := by
  unfold imaginaryBetaIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  let s := I*(t:ℂ)
  let u := ((b:ℂ)+1)*s
  let g := betaParameter b r
  have up : 0 ≤ u.re := by simp [u,s,mul_re]
  have J : imaginaryAngular b r t = Complex.exp (I*((clock b r*t:ℝ):ℂ))*centeredBeta g u := by
    rw [centeredBeta_angular g up,← integral_const_mul]
    unfold imaginaryAngular angularVolume
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    change Complex.exp (I*(t:ℂ)*imaginaryAngularPhase b (r:ℂ) x) =
      Complex.exp (I*((clock b r*t:ℝ):ℂ))*Complex.exp (-(angularTime g x:ℂ)*u)
    rw [imaginaryAngularPhase_ofReal hb hr,← Complex.exp_add]
    congr 1
    unfold u s g
    push_cast
    ring
  unfold imaginaryRadiusDensity imaginaryBetaMode closedCenteredCoeff
  rw [J]
  simp only [imaginaryGamma,s,u,g]
  ring

theorem pencil_two_imaginary_waves {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 1 < a) (hr : 0 < r) :
    (1+r)^(2*N+1)*2*(I^(N+1)*(
      (centeredSpeed N a (a/(a-1)):ℂ)*imaginaryBetaIntegral N a (r:ℂ)+
      (centeredSpeed N a⁻¹ (-(1/(a-1))):ℂ)*imaginaryBetaIntegral N a⁻¹ (r:ℂ))).re =
      -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  let U := centeredSpeed N a (a/(a-1))
  let V := centeredSpeed N a⁻¹ (-(1/(a-1)))
  let F (x : ℝ) := (1+x)^(2*N+1)*2*(I^(N+1)*(
    (U:ℂ)*imaginaryBetaIntegral N a (x:ℂ)+(V:ℂ)*imaginaryBetaIntegral N a⁻¹ (x:ℂ))).re
  let G (x : ℝ) := -x*(pencil N (a/(a-1)^2)).eval (-x)
  have ap : 0 < a := zero_lt_one.trans ha
  have bp : 0 < a⁻¹ := inv_pos.mpr ap
  have af : AnalyticOnNhd ℝ F (Ioi 0) := by
    intro x (hx : 0 < x)
    have U' := (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (U:ℂ)) (x:ℂ)).mul
      (imaginaryBetaIntegral_analyticAt hN ap hx)
    have V' := (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (V:ℂ)) (x:ℂ)).mul
      (imaginaryBetaIntegral_analyticAt hN bp hx)
    have Q := AnalyticAt.re_ofReal
      ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => I^(N+1)) (x:ℂ)).mul (U'.add V'))
    exact ((((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) x).add
      analyticAt_id).pow _).mul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (2:ℝ)) x)).mul Q
  have ag : AnalyticOnNhd ℝ G (Ioi 0) := by
    intro x _
    have P := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (pencil N (a/(a-1)^2))) (-x) (mem_univ _)
    exact analyticAt_id.neg.mul (P.comp analyticAt_id.neg)
  obtain ⟨x,⟨xp,hx⟩,_⟩ := exists_unique_radius ap (-1)
  have C : ContinuousAt (clock a) x := by
    let p (y : ℝ) := Real.log (normalizer a*y)+(a+1)*betaPeak (betaParameter a y)
    have p₀ : ContinuousAt p x := by
      have py : 0 < normalizer a*x := mul_pos (Real.exp_pos _) xp
      unfold p betaParameter betaPeak
      fun_prop (disch := positivity)
    apply p₀.congr
    filter_upwards [eventually_gt_nhds xp] with y hy
    exact (clock_eq_log_betaPeak ap hy.le).symm
  have J : ∀ᶠ y in 𝓝 x, y ∈ Ioi (0:ℝ) ∧ clock a y < 0 := by
    have n : Ioi (0:ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds xp
    exact (show ∀ᶠ y in 𝓝 x, y ∈ Ioi (0:ℝ) from n).and
      (C.eventually_lt continuousAt_const (by rw [hx]; norm_num))
  have M : F =ᶠ[𝓝 x] G := by
    filter_upwards [J] with y hy
    have yp : 0 < y := hy.1
    have yc := hy.2
    have yb := leftBeta_slow_clock_neg ha yp yc
    have g₀ : |betaParameter a y| ≤ 1 := by
      obtain ⟨l,u⟩ := leftBetaParameter_mem ha yp yc.le
      exact (abs_of_nonneg l).trans_le (u.trans (by norm_num))
    have g₁ : |betaParameter a⁻¹ y| ≤ 1 := by rwa [betaParameter_reciprocal ap yp.le]
    have e := pencil_two_centered_fourier ha yp hN yc yb
    simp only [← ofReal_exp,← ofReal_pow,← ofReal_mul] at e
    change (1+y)^(2*N+1)*((U:ℂ)*(∑' k : ℤ, centeredFourierMode N a y k)+
      (V:ℂ)*(∑' k : ℤ, centeredFourierMode N a⁻¹ y k)).re = G y at e
    rw [← e]
    unfold F
    rw [imaginaryBetaIntegral_ofReal N ap yp,imaginaryBetaIntegral_ofReal N bp yp]
    simp only [mul_add,add_re,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,zero_add,sub_zero,
      (imaginaryBetaMode_representation ap yc g₀ hN).2,
      (imaginaryBetaMode_representation bp yb g₁ hN).2]
    ring
  exact af.eqOn_of_preconnected_of_eventuallyEq ag (convex_Ioi _).isPreconnected xp M hr

end GLZ.WaveNodes
