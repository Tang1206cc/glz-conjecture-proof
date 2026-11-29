module

public import GLZ.BetaRightAmplitude
public import GLZ.BarnesPeriodic
public import GLZ.SectorRotation

/-! Both centered Beta amplitudes continue through the imaginary ray.
In this sector the periodic denominators cost at most one inverse radius. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.Binet GLZ.NegativeClock

noncomputable def rightBetaPeriodicDamping (b : ℝ) (w : ℂ) : ℂ :=
  (1-Complex.exp (barnesPeriodicPhase b w))⁻¹

theorem norm_rightBetaPeriodicDamping {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.im) :
    ‖rightBetaPeriodicDamping b w‖ ≤ 1+(2*Real.pi*b*w.im)⁻¹ := by
  let x := 2*Real.pi*b*w.im
  let E := Real.exp (-x)
  let K := 1-Complex.exp (barnesPeriodicPhase b w)
  have xp : 0 < x := by unfold x; positivity
  have D : (1+x)*E ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
    simpa only [add_comm x 1] using h
  have A : 1-E ≤ ‖K‖ := by
    have h := norm_sub_norm_le (1:ℂ) (Complex.exp (barnesPeriodicPhase b w))
    simpa only [norm_one,norm_exp,barnesPeriodicPhase_re,x,E,K] using h
  have H : x/(1+x) ≤ ‖K‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 1+x)).mpr
    have h := mul_le_mul_of_nonneg_right A (by positivity : 0 ≤ 1+x)
    nlinarith only [h,D]
  change ‖K⁻¹‖ ≤ 1+x⁻¹
  rw [norm_inv]
  exact (inv_anti₀ (div_pos xp (by positivity)) H).trans_eq (by field_simp [xp.ne']; ring)

def rightBetaWindow : Set ℂ := {w | -(w.im/3) < w.re ∧ w.re < w.im/3}

private def rightBetaClosedWindow : Set ℂ := {w | -(w.im/3) ≤ w.re ∧ w.re ≤ w.im/3}

private theorem rightBetaWindow_open : IsOpen rightBetaWindow :=
  (isOpen_lt (continuous_im.div_const 3).neg continuous_re).inter
    (isOpen_lt continuous_re (continuous_im.div_const 3))

private theorem rightBetaWindow_convex : Convex ℝ rightBetaWindow := by
  have L : Convex ℝ {w : ℂ | 0 < w.re+w.im/3} :=
    convex_halfSpace_gt (f := fun w : ℂ => w.re+w.im/3)
      ⟨fun x y => by rw [add_re,add_im]; ring,fun r x => by rw [smul_re,smul_im]; ring⟩ 0
  have R : Convex ℝ {w : ℂ | 0 < w.im/3-w.re} :=
    convex_halfSpace_gt (f := fun w : ℂ => w.im/3-w.re)
      ⟨fun x y => by rw [add_re,add_im]; ring,fun r x => by rw [smul_re,smul_im]; ring⟩ 0
  have e : rightBetaWindow = {w : ℂ | 0 < w.re+w.im/3} ∩ {w : ℂ | 0 < w.im/3-w.re} := by
    ext w
    change (-(w.im/3) < w.re ∧ w.re < w.im/3) ↔ (0 < w.re+w.im/3 ∧ 0 < w.im/3-w.re)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  rw [e]
  exact L.inter R

private theorem rightBetaWindow_closed_subset : closure rightBetaWindow ⊆ rightBetaClosedWindow := by
  apply closure_minimal
  · exact fun _ h => ⟨h.1.le,h.2.le⟩
  · exact (isClosed_le (continuous_im.div_const 3).neg continuous_re).inter
      (isClosed_le continuous_re (continuous_im.div_const 3))

private theorem rightBetaWindow_scaled {w : ℂ} (h : w ∈ rightBetaWindow) {t : ℝ} (ht : 0 < t) :
    w*(t:ℂ) ∈ rightBetaWindow := by
  change -(w.im/3) < w.re ∧ w.re < w.im/3 at h
  change -((w*(t:ℂ)).im/3) < (w*(t:ℂ)).re ∧ (w*(t:ℂ)).re < (w*(t:ℂ)).im/3
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,sub_zero]
  exact ⟨by nlinarith only [mul_lt_mul_of_pos_right h.1 ht],
    by nlinarith only [mul_lt_mul_of_pos_right h.2 ht]⟩

theorem imaginary_mem_rightBetaWindow : I ∈ rightBetaWindow := by
  change -(I.im/3) < I.re ∧ I.re < I.im/3
  norm_num

theorem rightBetaRay_mem_window {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) :
    leftBetaRay (-h) 1 ∈ rightBetaWindow := by
  let ρ := betaClockNorm (-h)
  have p : 0 < ρ := betaClockNorm_pos _
  change -((leftBetaRay (-h) 1).im/3) < (leftBetaRay (-h) 1).re ∧
    (leftBetaRay (-h) 1).re < (leftBetaRay (-h) 1).im/3
  rw [(leftBetaRay_parts (-h) 1).1,(leftBetaRay_parts (-h) 1).2]
  simp only [mul_one]
  have E : Real.pi/ρ/3 = (Real.pi/3)/ρ := by ring
  rw [E,← neg_div,div_lt_div_iff_of_pos_right p,div_lt_div_iff_of_pos_right p]
  exact ⟨by linarith only [hh.2,Real.pi_gt_three],by linarith only [hh.1,Real.pi_pos]⟩

private theorem rightBetaClosedWindow_bounds {w : ℂ} (h : w ∈ rightBetaClosedWindow) (wn : w ≠ 0) :
    0 < w.im ∧ ‖w‖ ≤ 2*w.im ∧ -(42/100)*‖w‖ ≤ w.re ∧ 0 < (w*rightBetaTimeDirection).re := by
  change -(w.im/3) ≤ w.re ∧ w.re ≤ w.im/3 at h
  have s : 0 ≤ w.im := by linarith only [h.1,h.2]
  have p : 0 < w.im := by
    refine lt_of_le_of_ne s (fun e => wn ?_)
    have q : w.re = 0 := by linarith only [h.1,h.2,e]
    exact Complex.ext (by simpa only [zero_re] using q) (by simpa only [zero_im] using e.symm)
  have N : ‖w‖ ≤ 2*w.im := by
    rw [Complex.norm_def]
    apply Real.sqrt_le_iff.mpr
    have S := pow_le_pow_left₀ (abs_nonneg w.re) (abs_le.mpr h) 2
    rw [sq_abs] at S
    refine ⟨by positivity,?_⟩
    rw [Complex.normSq_apply]
    nlinarith only [S,sq_nonneg w.im]
  have R : -(42/100)*‖w‖ ≤ w.re := by
    linarith only [h.1,im_le_norm w,norm_nonneg w]
  have W : 0 < (w*rightBetaTimeDirection).re := by
    rw [mul_re,rightBetaTimeDirection_parts.1,rightBetaTimeDirection_parts.2]
    linarith only [h.1,p]
  exact ⟨p,N,R,W⟩

noncomputable def rightBetaRotationAmplitude (a r sign b : ℝ) (w : ℂ) : ℂ :=
  (Complex.exp ((sign:ℂ)*rightBetaLog a w+rightBetaCommonLog (1+a) w)*
    betaSectorLaplace (betaParameter a r) (((1+a:ℝ):ℂ)*w) rightBetaTimeDirection)*
      rightBetaPeriodicDamping b w

private theorem rightBetaRotationAmplitude_diff {a r sign b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) {w : ℂ} (h : w ∈ rightBetaClosedWindow) (wn : w ≠ 0) :
    DifferentiableAt ℂ (rightBetaRotationAmplitude a r sign b) w := by
  obtain ⟨p,_,_,W⟩ := rightBetaClosedWindow_bounds h wn
  let B : ℝ := 1+a
  have Bp : 0 < B := by unfold B; positivity
  have d {k : ℝ} (kp : 0 < k) : DifferentiableAt ℂ (fun z : ℂ => rationalBinet ((k:ℂ)*z)) w := by
    have i : 0 < ((k:ℂ)*w).im := by simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos kp p
    exact (rationalBinet_deriv i).differentiableAt.comp w (by fun_prop)
  have L : DifferentiableAt ℂ (rightBetaLog a) w := by
    have e := (d ha).sub (d (k := 1) one_pos)
    change DifferentiableAt ℂ ((fun z : ℂ => rationalBinet ((a:ℂ)*z))-rationalBinet) w
    simpa only [ofReal_one,one_mul] using e
  have R : DifferentiableAt ℂ (rightBetaCommonLog B) w := by
    have e := (d Bp).sub (d (k := 2*B) (by positivity))
    change DifferentiableAt ℂ ((fun z : ℂ => rationalBinet ((B:ℂ)*z))-
      (fun z : ℂ => rationalBinet (2*((B:ℂ)*z)))) w
    simpa only [ofReal_mul,ofReal_ofNat,mul_assoc] using e
  have X : 0 < betaSectorLaplaceRate ((B:ℂ)*w) rightBetaTimeDirection := by
    unfold betaSectorLaplaceRate
    rw [mul_assoc,mul_re (B:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero,rightBetaTimeDirection_parts.1]
    exact add_pos (mul_pos Bp W) (by norm_num)
  have T : DifferentiableAt ℂ
      (fun z : ℂ => betaSectorLaplace (betaParameter a r) ((B:ℂ)*z) rightBetaTimeDirection) w :=
    ((betaSectorLaplace_analytic_parameter hg rightBetaTimeDirection_mem _ X).differentiableAt).comp w
      (by fun_prop)
  have P : DifferentiableAt ℂ (rightBetaPeriodicDamping b) w := by
    unfold rightBetaPeriodicDamping
    apply DifferentiableAt.inv
    · unfold barnesPeriodicPhase
      fun_prop
    · exact barnesPeriodic_denominator_ne hb p
  unfold rightBetaRotationAmplitude
  exact ((((L.const_mul _).add R).cexp).mul T).mul P

private theorem norm_rightBetaRotationAmplitude {a r sign b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ rightBetaClosedWindow \ {0},
      ‖rightBetaRotationAmplitude a r sign b w‖ ≤ C*(1+‖w‖⁻¹^2) := by
  let B : ℝ := 1+a
  let E := Real.exp (|sign| * (2 * |Real.log a|) + 2 * |Real.log 2|)
  let D := (Real.pi*b)⁻¹
  have Bp : 0 < B := by unfold B; positivity
  obtain ⟨K,Kp,KB⟩ := betaSectorLaplace_uniform_bound rightBetaTimeDirection_mem
  refine ⟨E*K*(1+D),by positivity,?_⟩
  intro w hw
  have wn : w ≠ 0 := hw.2
  obtain ⟨p,N,R,W⟩ := rightBetaClosedWindow_bounds hw.1 wn
  have wp : 0 < ‖w‖ := norm_pos_iff.mpr wn
  have L : ‖rightBetaLog a w‖ ≤ 2*|Real.log a| := by
    simpa only [rightBetaLog,Real.exp_log ha,Real.exp_zero,ofReal_one,one_mul,sub_zero] using
      rationalBinet_log_radius p R (Real.log a) 0
  have M : ‖rightBetaCommonLog B w‖ ≤ 2*|Real.log 2| := by
    have R' : -(42/100)*‖(B:ℂ)*w‖ ≤ ((B:ℂ)*w).re := by
      simp only [norm_mul,Complex.norm_of_nonneg Bp.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_left R Bp.le]
    have P' : 0 < ((B:ℂ)*w).im := by simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos Bp p
    simpa only [rightBetaCommonLog,Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_zero,ofReal_one,
      ofReal_ofNat,one_mul,zero_sub,abs_neg] using rationalBinet_log_radius P' R' 0 (Real.log 2)
  have C : ‖Complex.exp ((sign:ℂ)*rightBetaLog a w+rightBetaCommonLog B w)‖ ≤ E := by
    unfold E
    rw [norm_exp,Real.exp_le_exp]
    refine (re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left L (abs_nonneg _)) M
  have F : 0 ≤ (((B:ℂ)*w)*rightBetaTimeDirection).re := by
    rw [mul_assoc,mul_re (B:ℂ),ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg Bp.le W.le
  have P : ‖rightBetaPeriodicDamping b w‖ ≤ (1+D)*(1+‖w‖⁻¹^2) := by
    have g := norm_rightBetaPeriodicDamping hb p
    have j : (2*Real.pi*b*w.im)⁻¹ ≤ D*‖w‖⁻¹ := by
      unfold D
      rw [← mul_inv]
      apply inv_anti₀ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left N (show 0 ≤ Real.pi*b by positivity)]
    have u : ‖w‖⁻¹ ≤ 1+‖w‖⁻¹^2 := by nlinarith only [sq_nonneg (‖w‖⁻¹-1/2)]
    have a := mul_le_mul_of_nonneg_left u (show 0 ≤ D by positivity)
    nlinarith only [g,j,a,sq_nonneg (‖w‖⁻¹)]
  unfold rightBetaRotationAmplitude
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul C (KB hg F) (norm_nonneg _) (by positivity)) P
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem rightBetaRotation_eq {a r sign b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) {N : ℕ} (hN : 2 ≤ N) {W z : ℂ}
    (hz : z ∈ rightBetaWindow) (hW : 0 < (W*z).re) (hi : 0 < (W*I).re) :
    rotatedLaplace (rightBetaRotationAmplitude a r sign b) N W I =
      rotatedLaplace (rightBetaRotationAmplitude a r sign b) N W z := by
  let U := rightBetaWindow ∩ {w : ℂ | 0 < (W*w).re}
  have oU : IsOpen U := rightBetaWindow_open.inter
    (isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id)))
  have cU : Convex ℝ U := rightBetaWindow_convex.inter
    (convex_halfSpace_gt (f := fun w : ℂ => (W*w).re)
      ⟨fun x y => by rw [mul_add,add_re],fun t x => by
        rw [Complex.real_smul,show W*((t:ℂ)*x) = (t:ℂ)*(W*x) by ring]
        simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,smul_eq_mul]⟩ 0)
  have sU {w : ℂ} (h : w ∈ U) {t : ℝ} (ht : 0 < t) : w*(t:ℂ) ∈ U := by
    change w ∈ rightBetaWindow ∧ 0 < (W*w).re at h
    refine ⟨rightBetaWindow_scaled h.1 ht,?_⟩
    change 0 < (W*(w*(t:ℂ))).re
    simpa only [← mul_assoc,mul_re _ (t:ℂ),ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos h.2 ht
  have S : closure U \ {0} ⊆ rightBetaClosedWindow \ {0} := fun _ h =>
    ⟨rightBetaWindow_closed_subset (closure_mono inter_subset_left h.1),h.2⟩
  have d (w : ℂ) (h : w ∈ closure U \ {0}) :
      DifferentiableAt ℂ (rightBetaRotationAmplitude a r sign b) w :=
    rightBetaRotationAmplitude_diff ha hb hg (S h).1 (S h).2
  obtain ⟨C,Cp,K⟩ := norm_rightBetaRotationAmplitude (sign := sign) ha hb hg
  refine rotatedLaplace_eq_on_sector oU cU (by intro w hw t ht; exact @sU w hw t ht) ?_
    (fun w h => (d w h).continuousAt.continuousWithinAt) Cp (fun w h => K w (S h)) hN
    (fun w h => h.2) ⟨hz,hW⟩ (subset_closure (show I ∈ U from ⟨imaginary_mem_rightBetaWindow,hi⟩)) hi
  intro w hw
  have ne : w ≠ 0 := by
    intro e
    have h : 0 < (W*w).re := hw.2
    rw [e,mul_zero,zero_re] at h
    exact (lt_irrefl _) h
  exact (d w ⟨subset_closure hw,ne⟩).differentiableWithinAt

theorem rightBetaRotation_integrable {a r sign b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) {N : ℕ} (hN : 2 ≤ N) {W z : ℂ}
    (hz : z ∈ rightBetaWindow) (hW : 0 < (W*z).re) :
    IntegrableOn (rotatedIntegrand (rightBetaRotationAmplitude a r sign b) N W z) (Ioi 0) := by
  have zn : z ≠ 0 := fun e => hW.ne' (by rw [e,mul_zero,zero_re])
  have H (t : ℝ) (ht : 0 < t) : z*(t:ℂ) ∈ rightBetaClosedWindow \ {0} :=
    ⟨rightBetaWindow_closed_subset (subset_closure (rightBetaWindow_scaled hz ht)),
      mul_ne_zero zn (ofReal_ne_zero.mpr ht.ne')⟩
  obtain ⟨C,Cp,K⟩ := norm_rightBetaRotationAmplitude (sign := sign) ha hb hg
  apply rotatedIntegrand_integrable_on_ray zn _ Cp (fun t ht => K _ (H t ht)) hN hW
  intro t ht
  have D := (rightBetaRotationAmplitude_diff (sign := sign) ha hb hg (H t ht).1 (H t ht).2).continuousAt
  exact (ContinuousAt.comp (f := fun u : ℝ => z*(u:ℂ)) D (by fun_prop)).continuousWithinAt

end GLZ.WaveNodes
