module

public import GLZ.BetaRightDamping
public import GLZ.BetaRightModes

/-! The dominant radial range retains a strict real projection after
the exact periodic factors are restored. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock

noncomputable def rightBetaFastNormalized (a r t : ℝ) : ℂ :=
  let s := leftBetaRay (-clock a r) t
  let B := (1+a:ℝ)
  betaSectorNormalized (betaParameter a r) ((B:ℂ)*s) rightBetaTimeDirection*
    Complex.exp (rightBetaLog a s+rightBetaCommonLog B s)

noncomputable def rightBetaGap (a r t : ℝ) : ℂ :=
  leftBetaFrequency a (clock a r-a*clock a⁻¹ r) 0 (leftBetaRay (-clock a r) t)

noncomputable def rightBetaCorrectedGap (a r t : ℝ) : ℂ :=
  let s := leftBetaRay (-clock a r) t
  rightBetaGap a r t+2*rightBetaLog a s

noncomputable def rightBetaProjectionAmplitude (a r t : ℝ) (ε : ℂ) : ℂ :=
  let s := leftBetaRay (-clock a r) t
  rightBetaFastNormalized a r t*(rightBetaPeriodicDamping 1 s+
    ε*Complex.exp (-rightBetaCorrectedGap a r t)*rightBetaPeriodicDamping a s)

theorem norm_rightBetaFastNormalized_sub_one {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    ‖rightBetaFastNormalized a r t-1‖ ≤ 1/5 :=
  norm_rightBetaCombinedAmplitude_sub_one (rightBeta_parameter_mem ha hr hc) ha hc ht

private theorem norm_rightBetaFastNormalized_le {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    ‖rightBetaFastNormalized a r t‖ ≤ 6/5 := by
  have H := norm_rightBetaFastNormalized_sub_one ha hr hc ht
  have u := norm_add_le (rightBetaFastNormalized a r t-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at u
  linarith only [u,H]

theorem norm_rightBetaGap_le {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) (tp : 0 < t) :
    ‖rightBetaGap a r t‖ ≤ 6*((a-1)*t) := by
  let h := clock a r
  let s := leftBetaRay (-h) t
  let D := h-a*clock a⁻¹ r
  let Z := leftBetaFrequency a D 0 s
  have ap := sub_pos.mpr ha
  obtain ⟨d₀,d₁⟩ := rightBeta_clock_gap_bounds ha ha₂ hr hc
  change 0 ≤ D/(a-1) at d₀
  change D/(a-1) ≤ 33/20 at d₁
  have hd₀ : 0 ≤ D := by simpa only [zero_mul] using (le_div_iff₀ ap).mp d₀
  have hd₁ := (div_le_iff₀ ap).mp d₁
  change ‖Z‖ ≤ _
  unfold Z leftBetaFrequency
  rw [norm_mul,norm_leftBetaRay tp.le]
  have b : ‖(D:ℂ)-((Real.pi*(a-1):ℝ):ℂ)*I‖ ≤ 6*(a-1) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_of_nonneg hd₀,
      Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le ap.le)]
    nlinarith only [hd₁,ap,mul_le_mul_of_nonneg_right Real.pi_lt_four.le ap.le]
  simp only [Nat.cast_zero,mul_zero,zero_add,one_mul]
  exact (mul_le_mul_of_nonneg_right b tp.le).trans_eq (by ring)

private theorem norm_rightBetaCorrectedGap_le {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 1 ≤ t) :
    ‖rightBetaCorrectedGap a r t‖ ≤ 10*((a-1)*t) := by
  let L := rightBetaLog a (leftBetaRay (-clock a r) t)
  have tp : 0 < t := zero_lt_one.trans_le ht
  have ap := sub_pos.mpr ha
  have q := norm_rightBetaGap_le ha ha₂ hr hc tp
  have b := (norm_rightBetaLog_small_scale ha.le hc tp).2
  change ‖L‖ ≤ _ at b
  have B : ‖2*L‖ ≤ 4*(a-1) := by rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]; linarith only [b]
  change ‖rightBetaGap a r t+2*L‖ ≤ _
  exact (norm_add_le _ _).trans (by nlinarith only [q,B,mul_le_mul_of_nonneg_left ht ap.le])

private theorem norm_projection_perturbation {A e X G H : ℂ} (he : ‖e‖ = 1) (hX : ‖X‖ ≤ 1) :
    ‖A*(G+e*X*H)-A*(1+e*X)‖ ≤ ‖A‖*(‖1+e*X‖*‖G-1‖+‖H-G‖) := by
  rw [show A*(G+e*X*H)-A*(1+e*X) = A*((1+e*X)*(G-1)+e*X*(H-G)) by ring,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,he,one_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (H-G)) hX)

theorem rightBeta_coupled_positive_projection {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    (a-1)/10 ≤ (rightBetaProjectionAmplitude a r t (-1)).re ∧
      1/10 ≤ (rightBetaProjectionAmplitude a r t 1).re := by
  let h := clock a r
  let s := leftBetaRay (-h) t
  let β := (a-1)*t
  let Z := rightBetaCorrectedGap a r t
  let A := rightBetaFastNormalized a r t
  let X := Complex.exp (-Z)
  let G := rightBetaPeriodicDamping 1 s
  let H := rightBetaPeriodicDamping a s
  let E := Real.exp (-5*t)
  have tp : 0 < t := by linarith only [ht]
  have one : 1 ≤ t := by linarith only [ht]
  have bp : 0 ≤ β := mul_nonneg (sub_nonneg.mpr ha.le) tp.le
  have ep : 0 ≤ E := (Real.exp_pos _).le
  have i : 1+t⁻¹ ≤ 2 := by have q := inv_le_one_of_one_le₀ one; linarith only [q]
  have i₂ : (1+t⁻¹)^2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+t⁻¹) i 2).trans_eq (by norm_num)
  have T : t*E ≤ 1/10000 := rightBeta_large_radius_exp ht
  have E₁ : E ≤ 1/10000 := (le_mul_of_one_le_left ep one).trans T
  obtain ⟨x,y⟩ := rightBeta_corrected_frequency ha ha₂ hr hc ht
  change β ≤ Z.re at x
  change |Z.im| ≤ 2*Z.re at y
  have X₁ : ‖X‖ ≤ 1 := by
    unfold X
    rw [norm_exp,neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (bp.trans x)
  have D₁ : ‖G-1‖ ≤ 2*E := (norm_rightBetaDamping_sub_one_ray hc tp).trans
    ((mul_le_mul_of_nonneg_left i ep).trans_eq (by ring))
  have D₂ : ‖H-G‖ ≤ 8*E := by
    apply (norm_rightBetaDamping_difference_ray ha hc tp).trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) ep) i₂
      (by positivity) (by positivity)).trans_eq (by ring)
  have D₃ : ‖H-G‖ ≤ 64*β*E := by
    apply (norm_rightBetaDamping_difference_ray ha hc tp).trans
    have p : min 2 (16*(a-1)*t) ≤ 16*β := (min_le_right _ _).trans_eq (by unfold β; ring)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left p ep) i₂
      (by positivity) (by positivity)).trans_eq (by ring)
  have A₁ : ‖A-1‖ ≤ 1/5 := norm_rightBetaFastNormalized_sub_one ha.le hr hc ht
  have A₂ : ‖A‖ ≤ 6/5 := norm_rightBetaFastNormalized_le ha.le hr hc ht
  have lower : a-1 ≤ min 1 β := le_min (by linarith only [ha₂])
    (le_mul_of_one_le_right (sub_nonneg.mpr ha.le) one)
  have O : (1/5)*(a-1) ≤ (A*(1-X)).re :=
    (mul_le_mul_of_nonneg_left lower (by norm_num)).trans (betaRight_odd_projection A₁ bp x y)
  have V : (2/15:ℝ) ≤ (A*(1+X)).re := betaRight_even_projection A₁ y
  have U : ‖1-X‖ ≤ 20*β :=
    ((norm_one_sub_exp_neg_le (bp.trans x)).trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left (norm_rightBetaCorrectedGap_le ha ha₂ hr hc one) (by norm_num)).trans_eq (by ring))
  have J : ‖1+X‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith only [X₁])
  have epsOdd : ‖A*(G-X*H)-A*(1-X)‖ ≤ (a-1)/80 := by
    have p := norm_projection_perturbation (A := A) (e := -1) (X := X) (G := G) (H := H) (by norm_num) X₁
    simp only [neg_mul,one_mul,← sub_eq_add_neg] at p
    apply p.trans
    have q := add_le_add (mul_le_mul U D₁ (norm_nonneg _) (by positivity)) D₃
    calc
      _ ≤ (6/5)*(20*β*(2*E)+64*β*E) := mul_le_mul A₂ q (by positivity) (by norm_num)
      _ ≤ 125*(a-1)*(t*E) := by
        unfold β
        nlinarith only [mul_nonneg (sub_nonneg.mpr ha.le) (mul_nonneg tp.le ep)]
      _ ≤ _ := by
        have s := mul_le_mul_of_nonneg_left T (show 0 ≤ 125*(a-1) by positivity)
        linarith only [s]
  have epsEven : ‖A*(G+X*H)-A*(1+X)‖ ≤ 1/100 := by
    have p := norm_projection_perturbation (A := A) (e := 1) (X := X) (G := G) (H := H) (by norm_num) X₁
    simp only [one_mul] at p
    apply p.trans
    have q := add_le_add (mul_le_mul J D₁ (norm_nonneg _) (by norm_num)) D₂
    have k := mul_le_mul A₂ q (by positivity) (by norm_num)
    linarith only [k,E₁]
  constructor
  · change (a-1)/10 ≤ (A*(G+(-1)*X*H)).re
    simp only [neg_mul,one_mul,← sub_eq_add_neg]
    have H := (abs_le.mp ((abs_re_le_norm _).trans epsOdd)).1
    rw [sub_re] at H
    linarith only [H,O,ha]
  · change (1:ℝ)/10 ≤ (A*(G+1*X*H)).re
    rw [one_mul]
    have H := (abs_le.mp ((abs_re_le_norm _).trans epsEven)).1
    rw [sub_re] at H
    linarith only [H,V]

theorem rightBeta_fast_positive_projection {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 60 ≤ t) :
    3/4 ≤ (rightBetaFastNormalized a r t*rightBetaPeriodicDamping 1 (leftBetaRay (-clock a r) t)).re := by
  let A := rightBetaFastNormalized a r t
  let D := rightBetaPeriodicDamping 1 (leftBetaRay (-clock a r) t)
  have tp : 0 < t := by linarith only [ht]
  have i : 1+t⁻¹ ≤ 2 := by
    have h := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ t by linarith only [ht])
    linarith only [h]
  have E := (le_mul_of_one_le_left (Real.exp_pos (-5*t)).le
    (show (1:ℝ) ≤ t by linarith only [ht])).trans (rightBeta_large_radius_exp ht)
  have p := norm_rightBetaDamping_sub_one_ray hc tp
  have e : ‖D-1‖ ≤ 1/5000 := p.trans
    ((mul_le_mul E i (by positivity) (by norm_num)).trans_eq (by norm_num))
  have A₁ := norm_rightBetaFastNormalized_sub_one ha hr hc ht
  have A₂ := norm_rightBetaFastNormalized_le ha hr hc ht
  have r : 4/5 ≤ A.re := by
    have p := (abs_le.mp ((abs_re_le_norm _).trans A₁)).1
    rw [sub_re,one_re] at p
    linarith only [p]
  have d : ‖A*D-A‖ ≤ (6/5)*(1/5000) := by
    rw [show A*D-A = A*(D-1) by ring,norm_mul]
    exact mul_le_mul A₂ e (norm_nonneg _) (by norm_num)
  have n := (abs_le.mp ((abs_re_le_norm _).trans d)).1
  rw [sub_re] at n
  linarith only [r,n]

end GLZ.WaveNodes
