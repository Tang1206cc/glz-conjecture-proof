module

public import GLZ.BetaLeftProjection

/-! Geometry of the higher frequencies on the common Beta ray. The
principal damping controls both the angle and the higher-mode size. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock

theorem betaClockNorm_ge_pi (H : ℝ) : Real.pi ≤ betaClockNorm H := by
  unfold betaClockNorm
  exact (Real.le_sqrt Real.pi_pos.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg H))

theorem leftBetaDamping_ge_speed {a H t : ℝ} (ha : 1 ≤ a)
    (ht : betaClockNorm H ≤ t/2) : 18*(a-1) ≤ leftBetaDamping a H t := by
  have p : (9:ℝ) ≤ Real.pi^2 := by
    simpa only [show (3:ℝ)^2 = 9 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 2
  have r := betaClockNorm_pos H
  have t₀ : 0 ≤ t := by linarith only [r,ht]
  unfold leftBetaDamping
  apply (le_div_iff₀ r).mpr
  calc
    _ ≤ (9*t)*(a-1) := by
      have h : 18*betaClockNorm H ≤ 9*t := by linarith only [ht]
      nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha)]
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_right p (mul_nonneg (sub_nonneg.mpr ha) t₀)
      nlinarith only [q]

theorem leftBetaFrequency_re_mono {a D H t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (k : ℕ) :
    (leftBetaFrequency a D 0 (leftBetaRay H t)).re ≤
      (leftBetaFrequency a D k (leftBetaRay H t)).re := by
  rw [(leftBetaFrequency_parts _ _ _ _ _).1,(leftBetaFrequency_parts _ _ _ _ _).1]
  simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,one_mul]
  apply div_le_div_of_nonneg_right _ (betaClockNorm_pos H).le
  apply mul_le_mul_of_nonneg_right _ ht
  have h := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ 2*(k:ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) k])
    (mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr ha))
  linarith only [h]

theorem norm_leftBetaFrequency_le (a D : ℝ) (k : ℕ) (s : ℂ) :
    ‖leftBetaFrequency a D k s‖ ≤ (2*(k:ℝ)+1)*‖leftBetaFrequency a D 0 s‖ := by
  let K := 2*(k:ℝ)+1
  let q := Real.pi*(a-1)
  have K₁ : 1 ≤ K := by unfold K; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have K₀ := zero_le_one.trans K₁
  have e (x : ℝ) : ‖(D:ℂ)-(x:ℂ)*I‖ = Real.sqrt (D^2+x^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
      zero_mul,sub_zero,mul_one,zero_add,zero_sub]
    congr 1
    ring
  have E : leftBetaFrequency a D k s = ((D:ℂ)-(((K*q:ℝ):ℂ))*I)*s := by
    unfold leftBetaFrequency K q
    congr 3
    ring
  have Z : leftBetaFrequency a D 0 s = ((D:ℂ)-(q:ℂ)*I)*s := by
    simp [leftBetaFrequency,q]
  have S : Real.sqrt (D^2+(K*q)^2) ≤ K*Real.sqrt (D^2+q^2) := by
    rw [show K*Real.sqrt (D^2+q^2) = Real.sqrt (K^2*(D^2+q^2)) by
      rw [Real.sqrt_mul (sq_nonneg K),Real.sqrt_sq K₀]]
    apply Real.sqrt_le_sqrt
    have b := mul_le_mul_of_nonneg_right
      (show 1 ≤ K^2 by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one K₁ 2) (sq_nonneg D)
    nlinarith only [b]
  rw [E,Z,norm_mul,norm_mul,e,e]
  exact (mul_le_mul_of_nonneg_right S (norm_nonneg s)).trans_eq (by ring)

theorem norm_leftBetaPrincipalFrequency_le {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ≤ 0) (ht : 0 ≤ t) :
    let H := -clock a r
    let D := clock a r-a*clock a⁻¹ r
    let Z := leftBetaFrequency a D 0 (leftBetaRay H t)
    ‖Z‖ ≤ 2*Z.re := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  let Z := leftBetaFrequency a D 0 (leftBetaRay H t)
  have J := leftBetaFrequency_principal_im ha ha₂ hr hc ht
  change 0 ≤ Z.im ∧ Z.im ≤ (441/1000)*leftBetaDamping a H t at J
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
    ((radius_lt_half_of_clock_nonpos ha.le hr hc).trans (by norm_num))).le
  have Zp := leftBetaFrequency_re_ge ha.le Dp (neg_nonneg.mpr hc) ht 0
  have B₀ : 0 ≤ leftBetaDamping a H t := by
    unfold leftBetaDamping
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)) ht)
      (betaClockNorm_pos H).le
  have P : 0 ≤ Z.re := B₀.trans Zp
  have E : Z = (Z.re:ℂ)+(Z.im:ℂ)*I := (re_add_im Z).symm
  have K := norm_add_le (Z.re:ℂ) ((Z.im:ℂ)*I)
  rw [← E,norm_mul,norm_I,mul_one,norm_real,norm_real,
    Real.norm_of_nonneg P,Real.norm_of_nonneg J.1] at K
  linarith only [K,Zp,J.2,B₀]

theorem norm_one_sub_exp_neg_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1-Complex.exp (-z)‖ ≤ min 2 (2*‖z‖) := by
  have p : ‖Complex.exp (-z)‖ ≤ 1 := by
    rw [Complex.norm_exp,neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr hz
  have u : ‖1-Complex.exp (-z)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [p])
  apply le_min u
  rcases le_total ‖z‖ 1 with h | h
  · rw [norm_sub_rev,← norm_neg z]
    exact Complex.norm_exp_sub_one_le (by rwa [norm_neg])
  · linarith only [u,h]

end GLZ.WaveNodes
