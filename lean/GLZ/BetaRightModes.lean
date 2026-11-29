module

public import GLZ.BetaRightAmplitude

/-! The coupled principal mode keeps a positive damping and a uniform
projection on the right-hand side of the negative-axis clock. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex GLZ.NegativeClock

theorem rightBeta_clock_gap_bounds {a r : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) :
    (clock a r-a*clock a⁻¹ r)/(a-1) ∈ Icc (0:ℝ) (33/20) := by
  let b := a-1
  let D := clock a r-a*clock a⁻¹ r
  have ab : 0 < b := sub_pos.mpr ha
  have ap := zero_lt_one.trans ha
  have rs := rightBeta_radius_mem ha.le hr hc
  have dp : 0 < D := clock_gap_pos ha hr rs.2
  have T : (1+a)*Real.log a ≤ b*(9/4) := by
    have B := mul_le_mul_of_nonneg_left (log_trapezoid_bound ha.le) (show 0 ≤ 1+a by positivity)
    have e : (1+a)*((a^2-1)/(2*a)) = b*((1+a)^2/(2*a)) := by unfold b; field_simp [ap.ne']; ring
    rw [e] at B
    have p : (1+a)^2/(2*a) ≤ 9/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) (sub_nonpos.mpr ha₂),ha₂]
    exact B.trans (mul_le_mul_of_nonneg_left p ab.le)
  have G : -Real.log r ≤ 7/5 := by
    have p := Real.log_le_log (by norm_num : (0:ℝ) < 1/4) rs.1.le
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub,
      show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow] at p
    norm_num at p
    linarith only [p,log_two_lt]
  refine ⟨(div_pos dp ab).le,(div_le_iff₀ ab).mpr ?_⟩
  change D ≤ (33/20)*b
  unfold D
  rw [clock_reciprocal_gap ap hr]
  have q := mul_le_mul_of_nonneg_left G ab.le
  change (1+a)*Real.log a-b*(Real.log r+2) ≤ (33/20)*b
  linarith only [T,q]

theorem rightBeta_principal_frequency {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    let h := clock a r
    let D := h-a*clock a⁻¹ r
    let Z := leftBetaFrequency a D 0 (leftBetaRay (-h) t)
    2*(a-1)*t ≤ Z.re ∧ 0 ≤ Z.im ∧ Z.im ≤ (3/2)*Z.re := by
  let h := clock a r
  let D := h-a*clock a⁻¹ r
  let β := a-1
  let E := D/β
  let ρ := betaClockNorm (-h)
  let Z := leftBetaFrequency a D 0 (leftBetaRay (-h) t)
  obtain ⟨Ep,Eh⟩ : E ∈ Icc (0:ℝ) (33/20) := rightBeta_clock_gap_bounds ha ha₂ hr hc
  have βp : 0 < β := sub_pos.mpr ha
  have ρp : 0 < ρ := betaClockNorm_pos _
  have eD : D = β*E := by unfold E; field_simp [βp.ne']
  have zr : Z.re = (Real.pi^2-h*E)*(β*t/ρ) := by
    unfold Z
    rw [(leftBetaFrequency_parts _ _ _ _ _).1,eD]
    norm_num
    unfold β ρ
    ring
  have zi : Z.im = (Real.pi*(E+h))*(β*t/ρ) := by
    unfold Z
    rw [(leftBetaFrequency_parts _ _ _ _ _).2,eD]
    norm_num
    unfold β ρ
    ring
  have d : (9-33/20:ℝ) ≤ Real.pi^2-h*E := by
    have b : 9 ≤ Real.pi^2 :=
      (show (9:ℝ) = 3^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2)
    linarith only [b,(mul_le_of_le_one_left Ep hc.2).trans Eh]
  have l : Real.pi*(E+h) ≤ (3/2)*(Real.pi^2-h*E) := by
    have R : E+h ≤ 53/20 := by linarith only [Eh,hc.2]
    have M := mul_le_mul Real.pi_lt_d2.le R (add_nonneg Ep hc.1) (by norm_num)
    linarith only [M,d]
  refine ⟨?_,?_,?_⟩
  · rw [zr,← mul_div_assoc]
    apply (le_div_iff₀ ρp).mpr
    have U : 2*ρ ≤ Real.pi^2-h*E := by linarith only [d,betaClockNorm_right_le hc]
    have W := mul_le_mul_of_nonneg_right U (mul_pos βp ht).le
    change (2*β*t)*ρ ≤ _
    linarith only [W]
  · rw [zi]
    have h₀ : 0 ≤ h := hc.1
    positivity
  · rw [zi,zr]
    exact (mul_le_mul_of_nonneg_right l (div_nonneg (mul_pos βp ht).le ρp.le)).trans_eq (by ring)

theorem rightBeta_corrected_frequency {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    let h := clock a r
    let s := leftBetaRay (-h) t
    let Z := leftBetaFrequency a (h-a*clock a⁻¹ r) 0 s+2*rightBetaLog a s
    (a-1)*t ≤ Z.re ∧ |Z.im| ≤ 2*Z.re := by
  let h := clock a r
  let s := leftBetaRay (-h) t
  let Z := leftBetaFrequency a (h-a*clock a⁻¹ r) 0 s
  let L := rightBetaLog a s
  let β := (a-1)*t
  have tp : 0 < t := by linarith only [ht]
  have hp : 0 ≤ β := mul_nonneg (sub_nonneg.mpr ha.le) tp.le
  obtain ⟨Z₀,Z₁,Z₂⟩ := rightBeta_principal_frequency ha ha₂ hr hc tp
  rw [show 2*(a-1)*t = 2*β by unfold β; ring] at Z₀
  change 2*β ≤ Z.re at Z₀
  change 0 ≤ Z.im at Z₁
  change Z.im ≤ (3/2)*Z.re at Z₂
  have z : 1-a⁻¹ ≤ a-1 := by
    have ap := zero_lt_one.trans ha
    apply (sub_le_iff_le_add).mpr
    have H : 2 ≤ a+a⁻¹ := by
      apply (le_trans (show (2:ℝ) = (2*a)/a by field_simp [ap.ne']).le)
      rw [show a+a⁻¹ = (a^2+1)/a by field_simp [ap.ne']]
      exact (div_le_div_iff_of_pos_right ap).mpr (by nlinarith only [sq_nonneg (a-1)])
    linarith only [H]
  have L₀ : ‖L‖ ≤ β/50 := by
    apply (norm_rightBetaLog_inverse ha.le hc tp).trans
    apply (mul_le_mul_of_nonneg_left z (by positivity)).trans
    have h : (44/100)/t ≤ t/50 := by
      apply (div_le_iff₀ tp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left ht tp.le,ht]
    exact ((mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha.le)).trans_eq (by unfold β; ring))
  have A : -β/50 ≤ L.re := by
    have k := (abs_le.mp ((abs_re_le_norm L).trans L₀)).1
    linarith only [k]
  have B : |L.im| ≤ β/50 := (abs_im_le_norm L).trans L₀
  change β ≤ (Z+2*L).re ∧ |(Z+2*L).im| ≤ 2*(Z+2*L).re
  have zR : (Z+2*L).re = Z.re+2*L.re := by simp [add_re,mul_re]
  have zI : (Z+2*L).im = Z.im+2*L.im := by simp [add_im,mul_im]
  rw [zR,zI]
  refine ⟨by linarith only [Z₀,A,hp],?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg Z₁,abs_mul,show |(2:ℝ)| = 2 by norm_num]
  linarith only [Z₂,Z₀,A,B,hp]

end GLZ.WaveNodes
