module

public import GLZ.BinetRationalScale
public import GLZ.BarnesGeometry
public import GLZ.RationalExpHorner

/-! The Stirling ratio keeps a positive real projection on the
Barnes saddle ray and has a uniform lower modulus there. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.Binet GLZ.RationalIntervals

private theorem angular_cast_pos_small {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2))
    (hc : 3/10 ≤ Real.cos δ) :
    (4/5:ℝ) ≤ Real.cos (δ/2) := by
  have d : -(Real.pi/2) < δ/2 ∧ δ/2 < Real.pi/2 := by
    exact ⟨by linarith only [hδ.1,Real.pi_pos],by linarith only [hδ.2,Real.pi_pos]⟩
  have e := Real.cos_pos_of_mem_Ioo d
  apply (sq_le_sq₀ (by norm_num) e.le).mp
  have q := Real.cos_two_mul (δ/2)
  rw [show 2*(δ/2) = δ by ring] at q
  nlinarith only [q,hc]

private theorem exp_angle_le_five {δ : ℝ} (hδ : δ < Real.pi/2) : Real.exp δ ≤ 5 := by
  have h : δ ≤ 8/5 := by linarith only [hδ,Real.pi_lt_d4]
  apply (Real.exp_le_exp.mpr h).trans
  have B := (expHornerBound_contains (q := 8/5) (by decide +kernel)).2
  have U : (expHornerBound (8/5)).upper ≤ (5:ℚ) := by decide +kernel
  have V := (Rat.cast_le (K := ℝ)).mpr U
  push_cast at B V
  exact B.trans V

theorem angular_barnesGamma_bounds {a t δ : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (hδ : δ ∈ Ioo (0:ℝ) (Real.pi/2)) (hc : 3/10 ≤ Real.cos δ) :
    let R := scaleStirling 1 a (angularBinetPoint t δ)
    (4/5)*‖R‖ ≤ R.re ∧ 1/5 ≤ ‖R‖ ∧ ‖R‖ ≤ 27*max 1 (t^(-1/2:ℝ)) := by
  let R := scaleStirling 1 a (angularBinetPoint t δ)
  let L := angularScaleLog 1 a δ t
  let K := realMoment 0 t-realMoment 0 (a*t)
  have ap := zero_lt_one.trans_le ha
  have atp := mul_pos ap ht
  have R₀ : R = Complex.exp L := scaleStirling_angular_eq one_pos ap ht hδ
  have J := angularScaleLog_im_bound one_pos ap ht hδ
  have c := angular_cast_pos_small hδ hc
  have I : Real.cos (δ/2) ≤ Real.cos L.im := by
    have J' : |L.im| ≤ δ/2 := J
    rw [← Real.cos_abs L.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith only [hδ.2,Real.pi_pos]) J'
  have K₀ : 0 ≤ K := sub_nonneg.mpr (realMoment_zero_anti ht atp (le_mul_of_one_le_left ht.le ha))
  have D : ‖L-(K:ℂ)‖ ≤ δ := by
    have X := norm_moment_angular_sub_le ht (Ioo_subset_Icc_self hδ) hδ.2
    have Y := norm_moment_angular_sub_le atp (Ioo_subset_Icc_self hδ) hδ.2
    unfold L angularScaleLog K
    rw [one_mul,ofReal_sub,← moment_ofReal,← moment_ofReal]
    rw [show moment 0 (angularBinetPoint t δ)-moment 0 (angularBinetPoint (a*t) δ)-
      (moment 0 (t:ℂ)-moment 0 ((a*t:ℝ):ℂ)) =
      (moment 0 (angularBinetPoint t δ)-moment 0 (t:ℂ))-
      (moment 0 (angularBinetPoint (a*t) δ)-moment 0 ((a*t:ℝ):ℂ)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add X Y).trans_eq (by ring))
  have L₀ : -δ ≤ L.re := by
    have e := (abs_le.mp ((abs_re_le_norm _).trans D)).1
    rw [sub_re,ofReal_re] at e
    linarith only [K₀,e]
  have E : 1/5 ≤ Real.exp (-δ) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (Real.exp_pos _) (exp_angle_le_five hδ.2)
  change _*‖R‖ ≤ R.re ∧ _ ≤ ‖R‖ ∧ ‖R‖ ≤ _
  rw [R₀,norm_exp,Complex.exp_re]
  refine ⟨?_,E.trans (Real.exp_le_exp.mpr L₀),?_⟩
  · rw [mul_comm (4/5:ℝ)]
    exact mul_le_mul_of_nonneg_left (c.trans I) (Real.exp_pos _).le
  · have h := (angularStirlingLog_ratio_bound ha ht (Ioo_subset_Icc_self hδ) hδ.2).2
    rw [norm_exp] at h
    have E : (a:ℂ)*angularBinetPoint t δ = angularBinetPoint (a*t) δ := by
      simp only [angularBinetPoint,ofReal_mul,mul_assoc]
    rw [E] at h
    unfold L angularScaleLog
    simpa only [one_mul,neg_sub,ofReal_one,one_mul] using h

theorem barnesGamma_bounds_on_ray {a h t : ℝ} (ha : 1 ≤ a) (hh : 0 < h) (ht : 0 < t)
    (hc : 3/10 ≤ h/betaClockNorm h) :
    let R := scaleStirling 1 a (leftBetaRay h t)
    (4/5)*‖R‖ ≤ R.re ∧ 1/5 ≤ ‖R‖ ∧ ‖R‖ ≤ 27*max 1 (t^(-1/2:ℝ)) := by
  let s := leftBetaRay h t
  let δ := s.arg
  have ρp := betaClockNorm_pos h
  have p : 0 < s.re := by change 0 < (leftBetaRay h t).re; rw [(leftBetaRay_parts h t).1]; positivity
  have d : δ ∈ Ioo (0:ℝ) (Real.pi/2) := by
    refine ⟨?_,(abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl p))).2⟩
    change 0 < (leftBetaRay h t).arg
    rw [arg_leftBetaRay hh ht]
    exact Real.arctan_pos.mpr (div_pos Real.pi_pos hh)
  have sn : ‖s‖ = t := norm_leftBetaRay ht.le
  have e : s = angularBinetPoint t δ := by
    rw [angularBinetPoint,← sn]
    exact (norm_mul_exp_arg_mul_I s).symm
  have f : 3/10 ≤ Real.cos δ := by
    have sn₀ : s ≠ 0 := fun e => p.ne' (by rw [e,zero_re])
    rw [show δ = s.arg by rfl,Complex.cos_arg sn₀,sn,show s.re = h*t/betaClockNorm h from
      (leftBetaRay_parts h t).1,show h*t/betaClockNorm h/t = h/betaClockNorm h by field_simp [ρp.ne',ht.ne']]
    exact hc
  simpa only [← e] using angular_barnesGamma_bounds ha ht d f

end GLZ.WaveNodes
