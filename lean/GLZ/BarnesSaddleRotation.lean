module

public import GLZ.BarnesCorrection
public import GLZ.BarnesSaddleBoundary
public import GLZ.BetaModePair
public import GLZ.SectorRotation
import Mathlib.Topology.Sequences

/-! The Barnes main term rotates to the ray of its fast clock. The
integrable slow correction stays on the imaginary ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory GLZ.Binet GLZ.NegativeClock GLZ.AlternatingPoisson
open scoped Topology

noncomputable def barnesSaddleAmplitude (a r : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt a:ℂ)*scaleStirling 1 a w*barnesPeriodic a w*
    barnesSaddleBoundary (1+a) (Real.sqrt (a*r)) w

private theorem barnesPeriodic_diff {a : ℝ} (ha : 0 < a) {w : ℂ} (hi : 0 < w.im) :
    DifferentiableAt ℂ (barnesPeriodic a) w := by
  unfold barnesPeriodic barnesPeriodicPhase
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (barnesPeriodic_denominator_ne ha hi)

private theorem barnesSaddleAmplitude_continuousOn {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ContinuousOn (barnesSaddleAmplitude a r) {w : ℂ | 0 ≤ w.re ∧ 0 < w.im} := by
  intro w hw
  obtain ⟨hp,hi⟩ : 0 ≤ w.re ∧ 0 < w.im := hw
  have wn : w ≠ 0 := fun e => hi.ne' (by rw [e,zero_im])
  have d := differentiableAt_scaleStirling one_pos ha hp wn
  have S := barnesSaddleBoundary_continuousOn (1+a) (Real.sqrt_pos.mpr (mul_pos ha hr))
  have M : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ {z : ℂ | 0 ≤ z.re} \ {0} :=
    fun z hz => ⟨hz.1,fun e => hz.2.ne' (by rw [mem_singleton_iff.mp e,zero_im])⟩
  exact (((d.continuousAt.const_mul _).mul (barnesPeriodic_diff ha hi).continuousAt).continuousWithinAt).mul
    (S.mono M w ⟨hp,hi⟩)

private theorem barnesSaddleAmplitude_diff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {w : ℂ}
    (hp : 0 < w.re) (hi : 0 < w.im) :
    DifferentiableAt ℂ (barnesSaddleAmplitude a r) w := by
  have wn : w ≠ 0 := fun e => hi.ne' (by rw [e,zero_im])
  have d := differentiableAt_scaleStirling one_pos ha hp.le wn
  have yp := Real.sqrt_pos.mpr (mul_pos ha hr)
  have J : DifferentiableAt ℂ (barnesSaddleBoundary (1+a) (Real.sqrt (a*r))) w := by
    apply (barnesSaddleIntegral_differentiableAt (1+a) yp hp).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hp] with z hz
    exact barnesSaddleBoundary_eq (1+a) yp hz
  exact ((d.const_mul _).mul (barnesPeriodic_diff ha hi)).mul J

theorem barnesSplitWave_eq_rotating {a r : ℝ} (ha : 1 < a) (hr : 0 < r) {w : ℂ}
    (hw : 0 < w.re) (hi : 0 < w.im) :
    barnesSplitWave a (Real.sqrt (a*r)) w =
      -(Complex.exp (-(frequency (clock a r) 0*w))*barnesSaddleAmplitude a r w) := by
  have yp : 0 < Real.sqrt (a*r) := Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans ha) hr)
  rw [barnesSplitWave_eq_neg_core ha hr hw hi,barnesCore,barnesSaddleAmplitude,barnesSaddleBoundary_eq _ yp hw]
  have e : frequency (clock a r) 0 = (clock a r:ℂ)-(Real.pi:ℂ)*I := by
    norm_num [frequency,sub_eq_add_neg]
  rw [e]
  ring

theorem barnesSplitWave_eq_rotating_imaginary {a r : ℝ} (ha : 1 < a) (hr : 0 < r) {w : ℂ}
    (hw : w.re = 0) (hi : 0 < w.im) :
    barnesSplitWave a (Real.sqrt (a*r)) w =
      -(Complex.exp (-(frequency (clock a r) 0*w))*barnesSaddleAmplitude a r w) := by
  let Y := Real.sqrt (a*r)
  let U : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 < z.im}
  let F := barnesSplitWave a Y
  let G (z : ℂ) := -(Complex.exp (-(frequency (clock a r) 0*z))*barnesSaddleAmplitude a r z)
  let u (n : ℕ) := w+((((n:ℝ)+1)⁻¹:ℝ):ℂ)
  have ap := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have cF : ContinuousAt F w := by
    have L := (barnesRawWave_differentiableAt_imaginary ap yp (s := -w)
      (by rw [neg_re,hw,neg_zero]) (by rw [neg_im]; exact neg_ne_zero.mpr hi.ne')).continuousAt
    have r : ((a:ℂ)*w).re = 0 := by simp only [mul_re,ofReal_re,ofReal_im,hw,mul_zero,zero_mul,sub_zero]
    have i : ((a:ℂ)*w).im ≠ 0 := by
      simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero ap.ne' hi.ne'
    have R := (barnesRawWave_differentiableAt_imaginary (inv_pos.mpr ap) (div_pos yp ap) r i).continuousAt
    unfold F barnesSplitWave
    exact (L.comp (by fun_prop)).add ((by
      unfold barnesPeriodicPhase
      fun_prop : ContinuousAt (fun z : ℂ => Complex.exp (barnesPeriodicPhase 1 z)*(a:ℂ)) w).mul
        (R.comp (by fun_prop : ContinuousAt (fun z : ℂ => (a:ℂ)*z) w)))
  have cG : ContinuousWithinAt G U w := by
    have A := (barnesSaddleAmplitude_continuousOn ap hr) w (show w ∈ U from ⟨hw.ge,hi⟩)
    exact ((by fun_prop : ContinuousAt (fun z : ℂ => Complex.exp (-(frequency (clock a r) 0*z))) w)
      |>.continuousWithinAt.mul A).neg
  have uR (n : ℕ) : 0 < (u n).re := by simp only [u,add_re,ofReal_re,hw,zero_add]; positivity
  have uI (n : ℕ) : 0 < (u n).im := by simpa only [u,add_im,ofReal_im,add_zero] using hi
  have C : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have L : Tendsto u atTop (𝓝 w) := by
    have h := (continuous_ofReal.tendsto (0:ℝ)).comp C
    simpa only [u,Function.comp_def,ofReal_zero,add_zero] using ((tendsto_const_nhds (x := w)).add h)
  have LL : Tendsto u atTop (𝓝[U] w) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ L
    exact Eventually.of_forall (fun n => ⟨(uR n).le,uI n⟩)
  change F w = G w
  exact tendsto_nhds_unique_of_eventuallyEq (cF.tendsto.comp L) (cG.tendsto.comp LL)
    (Eventually.of_forall (fun n => barnesSplitWave_eq_rotating ha hr (uR n) (uI n)))

private def barnesRotationWindow (M : ℝ) : Set ℂ :=
  {w | 0 < w.re ∧ w.re < M*w.im}

private theorem barnesWindow_closed_subset (M : ℝ) :
    closure (barnesRotationWindow M) ⊆ {w : ℂ | 0 ≤ w.re ∧ w.re ≤ M*w.im} := by
  apply closure_minimal
  · exact fun _ h => ⟨h.1.le,h.2.le⟩
  · exact (isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re (continuous_im.const_mul _))

private theorem barnesWindow_bounds {M : ℝ} (hM : 0 < M) {w : ℂ}
    (hw : w ∈ closure (barnesRotationWindow M) \ {0}) : 0 ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ (M+1)*w.im := by
  obtain ⟨R,Q⟩ := barnesWindow_closed_subset M hw.1
  have ip : 0 < w.im := by
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (R.trans Q) hM) (fun e => hw.2 ?_)
    rw [← e,mul_zero] at Q
    exact mem_singleton_iff.mpr (Complex.ext (by simpa only [zero_re] using le_antisymm Q R)
      (by simpa only [zero_im] using e.symm))
  have n := norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg R,abs_of_pos ip] at n
  exact ⟨R,ip,by nlinarith only [n,Q]⟩

private theorem norm_barnesSaddleAmplitude_sector {a r M : ℝ} (ha : 1 < a) (hr : 0 < r) (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closure (barnesRotationWindow M) \ {0},
      ‖barnesSaddleAmplitude a r w‖ ≤ C*(1+‖w‖⁻¹^2) := by
  let Y := Real.sqrt (a*r)
  let E := Real.sqrt a*Real.exp (2*Real.log a)*(1+(M+1)/a)
  have ap := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  refine ⟨E*(2+2/Y),by unfold E Y; positivity,?_⟩
  intro w hw
  obtain ⟨R,ip,n⟩ := barnesWindow_bounds hM hw
  have P : ‖barnesPeriodic a w‖ ≤ 1+(M+1)/a := by
    have s := barnesPeriodic_close ap ip
    have u : ‖w‖/(a*w.im) ≤ (M+1)/a := by
      apply (div_le_div_iff₀ (mul_pos ap ip) ap).mpr
      nlinarith only [mul_le_mul_of_nonneg_right n ap.le]
    have t := norm_add_le (barnesPeriodic a w-1) 1
    rw [sub_add_cancel,norm_one] at t
    exact t.trans (by linarith only [s,u])
  have B : ‖scaleStirling 1 a w‖ ≤ Real.exp (2*Real.log a) := by
    apply (norm_scaleStirling_le one_pos ap R (show w ≠ 0 from hw.2)).trans
    rw [Real.log_one,zero_sub,abs_neg,abs_of_nonneg (Real.log_nonneg ha.le),Real.exp_le_exp]
    linarith only [Real.log_nonneg ha.le]
  have J := norm_barnesSaddleBoundary_le (1+a) yp R (show w ≠ 0 from hw.2)
  have J' : ‖barnesSaddleBoundary (1+a) Y w‖ ≤ (2+2/Y)*(1+‖w‖⁻¹^2) := by
    have k : ‖w‖⁻¹ ≤ 1+‖w‖⁻¹^2 := by nlinarith only [sq_nonneg (‖w‖⁻¹-1/2)]
    have t := mul_le_mul_of_nonneg_left k (show 0 ≤ 2/Y by positivity)
    rw [show 2/(‖w‖*Y) = (2/Y)*‖w‖⁻¹ by simp only [div_eq_mul_inv,mul_inv]; ring] at J
    nlinarith only [J,t,sq_nonneg (‖w‖⁻¹)]
  unfold barnesSaddleAmplitude
  rw [norm_mul,norm_mul,norm_mul,norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have t := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left B (Real.sqrt_nonneg _)) P
    (norm_nonneg _) (by positivity)) J' (norm_nonneg _) (by positivity)
  exact t.trans_eq (by unfold E; ring)

theorem barnesSaddleRotation_eq {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hh : 0 < clock a r)
    {N : ℕ} (hN : 2 ≤ N) :
    let h := clock a r
    rotatedLaplace (barnesSaddleAmplitude a r) N (frequency h 0) I =
      rotatedLaplace (barnesSaddleAmplitude a r) N (frequency h 0) (leftBetaRay h 1) := by
  let h := clock a r
  let ρ := betaClockNorm h
  let M := 1+h/Real.pi
  let U := barnesRotationWindow M
  let W := frequency h 0
  have Mp : 0 < M := by unfold M; positivity
  have ρp : 0 < ρ := betaClockNorm_pos _
  have oU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re (continuous_im.const_mul _))
  have cU : Convex ℝ U := by
    have e : U = {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < M*w.im-w.re} := by
      ext w
      change (0 < w.re ∧ w.re < M*w.im) ↔ (0 < w.re ∧ 0 < M*w.im-w.re)
      rw [sub_pos]
    rw [e]
    exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_gt (f := fun w : ℂ => M*w.im-w.re)
      ⟨fun x y => by rw [add_re,add_im]; ring,fun t x => by rw [smul_re,smul_im,smul_eq_mul]; ring⟩ 0)
  have sU {w : ℂ} (hw : w ∈ U) {t : ℝ} (ht : 0 < t) : w*(t:ℂ) ∈ U := by
    change 0 < w.re ∧ w.re < M*w.im at hw
    change 0 < (w*(t:ℂ)).re ∧ (w*(t:ℂ)).re < M*(w*(t:ℂ)).im
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,zero_mul,zero_add,sub_zero]
    exact ⟨mul_pos hw.1 ht,by nlinarith only [mul_lt_mul_of_pos_right hw.2 ht]⟩
  have wi (w : ℂ) (q : 0 < w.re) (p : w.re < M*w.im) : 0 < w.im :=
    pos_of_mul_pos_right (q.trans p) Mp.le
  have R (w : ℂ) : (W*w).re = h*w.re+Real.pi*w.im := by
    unfold W frequency
    simp only [mul_zero,zero_sub,mul_neg,mul_one,ofReal_neg,neg_mul,mul_re,mul_im,add_re,add_im,
      ofReal_re,ofReal_im,I_re,I_im,one_mul,zero_mul,sub_zero,zero_add,add_zero,neg_re,neg_im,neg_zero]
    ring
  have wU (w : ℂ) (hw : w ∈ U) : 0 < (W*w).re := by
    rw [R]
    exact add_pos (mul_pos hh hw.1) (mul_pos Real.pi_pos (wi w hw.1 hw.2))
  have h₀ : leftBetaRay h 1 ∈ U := by
    change 0 < (leftBetaRay h 1).re ∧ (leftBetaRay h 1).re < M*(leftBetaRay h 1).im
    rw [(leftBetaRay_parts h 1).1,(leftBetaRay_parts h 1).2]
    simp only [mul_one]
    rw [← mul_div_assoc,
      div_lt_div_iff_of_pos_right ρp]
    have e : M*Real.pi = Real.pi+h := by unfold M; field_simp [Real.pi_ne_zero]
    rw [e]
    exact ⟨div_pos hh ρp,by linarith only [Real.pi_pos]⟩
  have hI : I ∈ closure U := by
    let v (n : ℕ) := ((((M/2)*((n:ℝ)+1)⁻¹:ℝ):ℂ)+I)
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨v,fun n => ?_,?_⟩
    · change 0 < (v n).re ∧ (v n).re < M*(v n).im
      simp only [v,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,add_zero,zero_add,mul_one]
      refine ⟨by positivity,?_⟩
      have q : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      nlinarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ M/2 by positivity),Mp]
    · have C : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
        simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have D : Tendsto (fun n : ℕ => M/2*((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using C.const_mul (M/2)
      have E := ((continuous_ofReal.tendsto (0:ℝ)).comp D).add_const I
      simpa only [v,Function.comp_def,ofReal_mul,mul_zero,zero_add,ofReal_zero] using E
  have cw : closure U \ {0} ⊆ {w : ℂ | 0 ≤ w.re ∧ 0 < w.im} := fun w hw =>
    ⟨(barnesWindow_bounds Mp hw).1,(barnesWindow_bounds Mp hw).2.1⟩
  obtain ⟨C,Cp,cb⟩ := norm_barnesSaddleAmplitude_sector ha hr Mp
  apply rotatedLaplace_eq_on_sector oU cU (by intro w hw t ht; exact @sU w hw t ht) _
    ((barnesSaddleAmplitude_continuousOn (zero_lt_one.trans ha) hr).mono cw) Cp cb hN wU h₀ hI
  · simpa only [R,I_re,I_im,mul_zero,zero_add,mul_one] using Real.pi_pos
  · intro w hw
    exact (barnesSaddleAmplitude_diff (zero_lt_one.trans ha) hr hw.1 (wi w hw.1 hw.2)).differentiableWithinAt

theorem barnesRawPair_eq_core_ray {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hh : 0 < clock a r)
    {N : ℕ} (hN : 2 ≤ N) :
    let h := clock a r
    barnesRawPair N a r =
      -rotatedLaplace (barnesSaddleAmplitude a r) N (frequency h 0) (leftBetaRay h 1)-
        (∫ t in Ioi (0:ℝ), barnesSlowCorrectionDensity N a r t) := by
  dsimp only
  rw [← barnesSaddleRotation_eq ha hr hh hN,
    barnesRawPair_eq_split_sub (by omega) (zero_lt_one.trans ha) hr]
  congr 1
  rw [rotatedLaplace,← integral_const_mul,← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  have R : (I*(t:ℂ)).re = 0 := by simp only [mul_re,I_re,I_im,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero]
  have Z : 0 < (I*(t:ℂ)).im := by simpa only [mul_im,I_re,I_im,ofReal_re,ofReal_im,mul_zero,zero_mul,
    one_mul,zero_add] using ht
  change barnesSplitDensity N a r t = -(I^(N+1)*rotatedIntegrand
    (barnesSaddleAmplitude a r) N (frequency (clock a r) 0) I t)
  rw [barnesSplitDensity,barnesSplitWave_eq_rotating_imaginary ha hr R Z]
  unfold rotatedIntegrand
  rw [mul_pow,pow_succ' I,← mul_assoc (frequency (clock a r) 0) I]
  ring

theorem barnesSaddleIntegrand_integrable {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hh : 0 < clock a r)
    {N : ℕ} (hN : 2 ≤ N) :
    let h := clock a r
    IntegrableOn (rotatedIntegrand (barnesSaddleAmplitude a r) N (frequency h 0) (leftBetaRay h 1))
      (Ioi 0) := by
  let h := clock a r
  let ρ := betaClockNorm h
  let M := 1+h/Real.pi
  let z := leftBetaRay h 1
  let W := frequency h 0
  have zn : z ≠ 0 := by
    intro e
    have R : ‖z‖ = 1 := norm_leftBetaRay (by norm_num)
    rw [e,norm_zero] at R
    norm_num at R
  have ρp := betaClockNorm_pos h
  have Mp : 0 < M := by unfold M; positivity
  have p {t : ℝ} (ht : 0 < t) : 0 < (leftBetaRay h t).re ∧ 0 < (leftBetaRay h t).im := by
    rw [(leftBetaRay_parts h t).1,(leftBetaRay_parts h t).2]
    constructor <;> positivity
  have ray {t : ℝ} (ht : 0 < t) : z*(t:ℂ) ∈ closure (barnesRotationWindow M) \ {0} := by
    refine ⟨subset_closure ?_,mul_ne_zero zn (ofReal_ne_zero.mpr ht.ne')⟩
    change z*(t:ℂ) ∈ barnesRotationWindow M
    rw [show z*(t:ℂ) = leftBetaRay h t from leftBetaRay_mul_real h t]
    refine ⟨(p ht).1,?_⟩
    rw [(leftBetaRay_parts h t).1,(leftBetaRay_parts h t).2,← mul_div_assoc]
    apply (div_lt_div_iff_of_pos_right ρp).mpr
    rw [← mul_assoc,show M*Real.pi = h+Real.pi by unfold M; field_simp [Real.pi_ne_zero] <;> ring]
    exact mul_lt_mul_of_pos_right (by linarith only [Real.pi_pos]) ht
  have H : 0 < (W*z).re := by
    change 0 < (frequency h 0*leftBetaRay h 1).re
    rw [leftBetaRay_carrier,ofReal_re]
    exact ρp
  obtain ⟨C,Cp,cb⟩ := norm_barnesSaddleAmplitude_sector ha hr Mp
  apply rotatedIntegrand_integrable_on_ray zn _ Cp (fun t ht => cb _ (ray ht)) hN H
  intro t ht
  have e : z*(t:ℂ) = leftBetaRay h t := leftBetaRay_mul_real h t
  have D := (barnesSaddleAmplitude_diff (zero_lt_one.trans ha) hr
    (e.symm ▸ (p ht).1) (e.symm ▸ (p ht).2)).continuousAt
  exact (ContinuousAt.comp (f := fun u : ℝ => z*(u:ℂ)) D (by fun_prop)).continuousWithinAt

end GLZ.WaveNodes
