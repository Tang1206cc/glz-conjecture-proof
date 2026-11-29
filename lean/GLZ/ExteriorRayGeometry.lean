module

public import GLZ.ExteriorSectorGeometry
public import GLZ.ExteriorRadialPair
public import GLZ.BetaRadialCarrier
public import GLZ.ExteriorExponentialSector

/-! Both exterior waves are expressed on the fast ray. The rate
difference has a uniform positive projection on this ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock GLZ.PositivePhase GLZ.ExteriorGamma

noncomputable def exteriorGapRate (a κ : ℝ) : ℂ :=
  ((κ*(1-a⁻¹):ℝ):ℂ)*((2*exteriorDifferenceOffset a κ:ℝ)-(Real.pi:ℂ)*I)

noncomputable def exteriorFastAngle (a κ : ℝ) : ℝ :=
  Real.arctan (Real.pi/clock a (a/κ^2))

noncomputable def exteriorProjectionAngle (a κ : ℝ) : ℝ :=
  max (exteriorFastAngle a κ) (exteriorDifferenceAngle a κ-exteriorFastAngle a κ)

theorem exterior_real_gap_rate {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    let A := a-1
    let B := 1-a⁻¹
    let b := κ/A
    realExteriorRate A B b-realExteriorRate B A b = exteriorGapRate a κ := by
  dsimp only
  rw [(exteriorRealRates_eq ha hk).1,(exteriorRealRates_eq ha hk).2,← exteriorSaddlePhase_eq_clock ha hk,
    exteriorGapRate,exteriorVelocityGap_eq_offset ha]
  push_cast
  ring

theorem exterior_fast_rate_on_ray {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    let h := clock a (a/κ^2)
    realExteriorRate (1-a⁻¹) (a-1) (κ/(a-1))*leftBetaRay h 1 =
      (((κ*a⁻¹)*betaClockNorm h:ℝ):ℂ) := by
  let h := clock a (a/κ^2)
  let R := betaClockNorm h
  have r : R ≠ 0 := (betaClockNorm_pos h).ne'
  have E : R^2 = h^2+Real.pi^2 := betaClockNorm_sq h
  change _*leftBetaRay h 1 = (((κ*a⁻¹)*R:ℝ):ℂ)
  rw [(exteriorRealRates_eq ha hk).1,leftBetaRay]
  change ((κ*a⁻¹:ℝ):ℂ)*((h:ℂ)-(Real.pi:ℂ)*I)*
    (((h*1/R:ℝ):ℂ)+((Real.pi*1/R:ℝ):ℂ)*I) = (((κ*a⁻¹)*R:ℝ):ℂ)
  apply Complex.ext
  · simp only [mul_re,add_re,sub_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,
      mul_im,sub_im,add_im,zero_add,add_zero,zero_sub]
    have a : (κ*a⁻¹*h)*(h*1/R)-(-(κ*a⁻¹*Real.pi))*(Real.pi*1/R) = (κ*a⁻¹)*R := by
      field_simp [r]
      linear_combination -E
    convert a using 1 <;> ring
  · simp only [mul_re,add_re,sub_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,
      mul_im,sub_im,add_im,zero_add,add_zero,zero_sub]
    ring

theorem leftBetaRay_cos_lower {h t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) :
    (3/10)*‖leftBetaRay h t‖ ≤ (leftBetaRay h t).re := by
  have hp := zero_lt_one.trans_le hh
  have s : betaClockNorm h ≤ (10/3)*h := by
    apply (sq_le_sq₀ (betaClockNorm_pos h).le (by positivity)).mp
    rw [betaClockNorm_sq]
    have p := pow_le_pow_left₀ Real.pi_pos.le (show Real.pi ≤ 1571/500 by linarith only [Real.pi_lt_d4]) 2
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hh 2
    nlinarith only [p,h]
  rw [norm_leftBetaRay ht.le,(leftBetaRay_parts h t).1]
  apply (le_div_iff₀ (betaClockNorm_pos h)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right s ht.le]

theorem arg_exteriorGapRate {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    (exteriorGapRate a κ).arg = -exteriorDifferenceAngle a κ := by
  let g := exteriorDifferenceOffset a κ
  let z : ℂ := (Real.pi:ℂ)+(2*g:ℝ)*I
  have zp : 0 < z.re := by simpa only [z,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero] using Real.pi_pos
  have zn : z ≠ 0 := fun e => zp.ne' (by rw [e,zero_re])
  have p := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl zp))
  have e : z.arg = Real.arctan (2*g/Real.pi) := by
    rw [← Real.arctan_tan p.1 p.2,Complex.tan_arg]
    simp only [z,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,
      add_im,mul_im,mul_one,zero_add]
  have eZ : ((2*g:ℝ):ℂ)-(Real.pi:ℂ)*I = z*(-I) := by unfold z; push_cast; linear_combination (2*g:ℂ)*Complex.I_sq
  rw [exteriorGapRate,arg_real_mul _ (mul_pos hk (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha))),← show g = exteriorDifferenceOffset a κ from rfl,eZ]
  rw [arg_mul zn (neg_ne_zero.mpr I_ne_zero) (by rw [arg_neg_I]; exact ⟨by linarith only [p.1],by linarith only [p.2,Real.pi_pos]⟩),
    arg_neg_I,e,exteriorDifferenceAngle]
  unfold g
  ring

theorem exterior_projectionAngle_bound {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) :
    exteriorProjectionAngle a κ+(1/2)*min (exteriorFastAngle a κ) (-Real.log a⁻¹) ≤ 153/100 := by
  unfold exteriorProjectionAngle exteriorFastAngle
  rw [← max_add_add_right]
  apply max_le (exterior_angle_clock_bound ha hk hk₂ hh)
  have E := exterior_differenceAngle_clock_bound ha hk hk₂ hh
  have M := mul_le_mul_of_nonneg_left (min_le_left (Real.arctan (Real.pi/clock a (a/κ^2))) (-Real.log a⁻¹))
    (show (0:ℝ) ≤ 1/2 by norm_num)
  linarith only [E,M]

theorem exteriorProjectionAngle_mem {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) :
    exteriorProjectionAngle a κ ∈ Icc (0:ℝ) (153/100) := by
  have d : 0 ≤ exteriorFastAngle a κ := by unfold exteriorFastAngle; exact Real.arctan_nonneg.mpr (div_nonneg Real.pi_pos.le (zero_le_one.trans hh))
  refine ⟨d.trans (le_max_left _ _),?_⟩
  have dl : 0 ≤ -Real.log a⁻¹ := neg_nonneg.mpr (Real.log_nonpos (by positivity) (inv_lt_one_of_one_lt₀ ha).le)
  have L := exterior_projectionAngle_bound ha hk hk₂ hh
  linarith only [L,mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (le_min d dl)]

theorem exteriorGapRate_sector {a κ t : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) (ht : 0 < t) :
    let w := leftBetaRay (clock a (a/κ^2)) t
    let G := exteriorGapRate a κ*w
    InRightSector (Real.tan (exteriorProjectionAngle a κ)) G ∧
      (1/10)*κ*(1-a⁻¹)*t ≤ G.re := by
  let h := clock a (a/κ^2)
  let θ := exteriorProjectionAngle a κ
  let w := leftBetaRay h t
  let D := exteriorGapRate a κ
  have x : D.im = -(κ*(1-a⁻¹)*Real.pi) := by
    unfold D exteriorGapRate
    push_cast
    simp [mul_im,mul_re,sub_im,sub_re]
  have δ : w.arg = exteriorFastAngle a κ := arg_leftBetaRay (zero_lt_one.trans_le hh) ht
  have ψ : D.arg = -exteriorDifferenceAngle a κ := arg_exteriorGapRate ha hk
  have psi_pos : 0 < exteriorDifferenceAngle a κ := sub_pos.mpr (Real.arctan_lt_pi_div_two _)
  have q := exteriorProjectionAngle_mem ha hk hk₂ hh
  have argb : |D.arg+w.arg| ≤ θ := by
    rw [ψ,δ,abs_le]
    constructor
    · have Q : exteriorDifferenceAngle a κ-exteriorFastAngle a κ ≤ θ := le_max_right _ _
      linarith only [Q]
    · have Q : exteriorFastAngle a κ ≤ θ := le_max_left _ _
      linarith only [Q,psi_pos]
  have Dn : D ≠ 0 := by
    intro e
    rw [e,zero_im] at x
    exact (neg_ne_zero.mpr (mul_pos (mul_pos hk (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha))) Real.pi_pos).ne') x.symm
  have wn : w ≠ 0 := norm_pos_iff.mp (by rwa [norm_leftBetaRay ht.le])
  have arg : |(D*w).arg| ≤ θ := by
    rw [arg_mul Dn wn (by
      have Q := abs_le.mp argb
      exact ⟨by linarith only [Q.1,q.2,Real.pi_gt_d4],by linarith only [Q.2,q.2,Real.pi_gt_d4]⟩)]
    exact argb
  refine ⟨InRightSector.of_abs_arg_le arg (by linarith only [q.2,Real.pi_gt_d4]),?_⟩
  have Q := re_ge_norm_of_abs_arg_le (arg.trans q.2)
  have P := abs_im_le_norm D
  have d₀ : 0 ≤ 1-a⁻¹ := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ha).le
  rw [x,abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg hk.le d₀) Real.pi_pos.le)] at P
  rw [norm_mul,norm_leftBetaRay ht.le] at Q
  have F := mul_le_mul_of_nonneg_right P ht.le
  have B := mul_le_mul_of_nonneg_left (show (5/2:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three])
    (show 0 ≤ κ*(1-a⁻¹)*t by have := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha); positivity)
  nlinarith only [Q,F,B]

private theorem kappa_offset_upper {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    κ*exteriorDifferenceOffset a κ ≤ 1 := by
  have ep : a⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨by positivity,inv_lt_one_of_one_lt₀ ha⟩
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr hk)
  rw [Real.log_inv] at L
  have P := mul_le_mul_of_nonneg_left L hk.le
  rw [mul_sub,mul_inv_cancel₀ hk.ne',mul_one] at P
  have Q := mul_le_mul_of_nonneg_left (exteriorEtaOffset_le_one ep) hk.le
  unfold exteriorDifferenceOffset
  linarith only [P,Q]

theorem exteriorGapRate_norm_le {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2) :
    ‖exteriorGapRate a κ‖ ≤ 7*(1-a⁻¹) := by
  let g := exteriorDifferenceOffset a κ
  have dp : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have k : κ ≤ 3/2 := (sq_le_sq₀ hk.le (by norm_num)).mp (hk₂.trans (by norm_num))
  have g₂ : |κ*g| ≤ 1 := by
    apply abs_le.mpr
    refine ⟨?_,kappa_offset_upper ha hk⟩
    have H := mul_le_mul_of_nonneg_left (exterior_differenceOffset_lower ha hk hk₂) hk.le
    linarith only [H,k]
  have B : κ*Real.pi ≤ 5 := by
    have h := mul_le_mul k (show Real.pi ≤ (16/5:ℝ) by linarith only [Real.pi_lt_d4]) Real.pi_pos.le
      (show (0:ℝ) ≤ 3/2 by norm_num)
    linarith only [h]
  unfold exteriorGapRate
  rw [norm_mul,norm_real,Real.norm_of_nonneg (mul_nonneg hk.le dp.le)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg hk.le dp.le)).trans
  rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  rw [Real.norm_eq_abs]
  have C : κ*|2*g| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have E : κ*|g| = |κ*g| := by rw [abs_mul,abs_of_pos hk]
    linarith only [g₂,E]
  have Q := mul_le_mul_of_nonneg_right (add_le_add C B) dp.le
  nlinarith only [Q]

theorem exterior_radial_rate_lower {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (he : 1/2 ≤ a⁻¹) :
    1/2 ≤ (κ*a⁻¹)*betaClockNorm (clock a (a/κ^2)) := by
  let η := a⁻¹
  let h := clock a (a/κ^2)
  let y := κ*(1+η)/2
  have ep : 0 < η := by unfold η; positivity
  have el : η < 1 := inv_lt_one_of_one_lt₀ ha
  have fp : 0 < κ*η := mul_pos hk ep
  change 1/2 ≤ (κ*η)*betaClockNorm h
  rcases le_or_gt (1/3:ℝ) κ with k|k
  · have B := mul_le_mul k he (show (0:ℝ) ≤ 1/2 by norm_num) hk.le
    have C := mul_le_mul B (Real.pi_gt_three.le.trans (betaClockNorm_ge_pi h))
      (show (0:ℝ) ≤ 3 by norm_num) fp.le
    linarith only [C]
  · have v : 0 ≤ y := by unfold y; positivity
    have y₁ : y ≤ 1/3 := by
      have H := mul_le_mul_of_nonneg_left (show 1+η ≤ 2 by linarith only [el]) hk.le
      unfold y
      linarith only [H,k]
    have hY : Real.arsinh y ≤ y := Real.sinh_le_sinh.mp (by rw [Real.sinh_arsinh]; exact Real.self_le_sinh_iff.mpr v)
    have S : 1 ≤ exteriorStationaryValue a κ := by
      have P := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2*y by positivity)
      have Q := pow_le_pow_left₀ v y₁ 2
      have E := Real.one_le_cosh (Real.arsinh y)
      unfold exteriorStationaryValue exteriorStation
      change 1 ≤ 2*Real.cosh (Real.arsinh y)-κ*(1+η)*Real.arsinh y
      rw [show κ*(1+η) = 2*y by unfold y; ring]
      nlinarith only [P,Q,E]
    have L := exteriorStationaryValue_eq_clock ha hk
    have A : exteriorVelocityGap a κ ≤ 1/2 := by
      rw [exteriorVelocityGap_eq_offset ha]
      have E := mul_le_mul (kappa_offset_upper ha hk) (show 1-a⁻¹ ≤ 1/2 by linarith only [he])
        (sub_nonneg.mpr el.le) (zero_le_one)
      nlinarith only [E]
    have B : h ≤ betaClockNorm h := by
      apply (abs_le.mp ?_).2
      apply (sq_le_sq₀ (abs_nonneg h) (betaClockNorm_pos h).le).mp
      rw [sq_abs,betaClockNorm_sq]
      linarith only [sq_nonneg Real.pi]
    have E := mul_le_mul_of_nonneg_left B fp.le
    change exteriorStationaryValue a κ-exteriorVelocityGap a κ = (κ*η)*h at L
    linarith only [L,S,A,E]

end GLZ.WaveNodes
