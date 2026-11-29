module

public import GLZ.BetaLeftGeometry
public import GLZ.BetaNormalizedAmplitude

/-! The left-window ray supplies a uniform principal-mode projection
even when the odd-order difference vanishes with the speed gap. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex MeasureTheory GLZ.NegativeClock

noncomputable def leftBetaRay (H t : ℝ) : ℂ :=
  ((H*t/betaClockNorm H:ℝ):ℂ)+((Real.pi*t/betaClockNorm H:ℝ):ℂ)*I

theorem leftBetaRay_parts (H t : ℝ) :
    (leftBetaRay H t).re = H*t/betaClockNorm H ∧
      (leftBetaRay H t).im = Real.pi*t/betaClockNorm H := by
  simp [leftBetaRay,mul_re,mul_im]

theorem norm_leftBetaRay {H t : ℝ} (ht : 0 ≤ t) : ‖leftBetaRay H t‖ = t := by
  let ρ := betaClockNorm H
  have p : 0 < ρ := betaClockNorm_pos H
  rw [Complex.norm_def,Complex.normSq_apply,(leftBetaRay_parts H t).1,(leftBetaRay_parts H t).2]
  have E : (H*t/ρ)^2+(Real.pi*t/ρ)^2 = t^2 := calc
    _ = ((H*t)^2+(Real.pi*t)^2)/ρ^2 := by rw [div_pow,div_pow,add_div]
    _ = _ := by
      apply (div_eq_iff (pow_ne_zero 2 p.ne')).mpr
      rw [show ρ^2 = H^2+Real.pi^2 from betaClockNorm_sq H]
      ring
  simp only [← pow_two]
  rw [E,Real.sqrt_sq ht]

noncomputable def leftBetaFrequency (a D : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ((D:ℂ)-(((2*(k:ℝ)+1)*Real.pi*(a-1):ℝ):ℂ)*I)*s

noncomputable def leftBetaDamping (a H t : ℝ) : ℝ :=
  (a-1)*Real.pi^2*t/betaClockNorm H

theorem leftBetaFrequency_parts (a D H t : ℝ) (k : ℕ) :
    let z := leftBetaFrequency a D k (leftBetaRay H t)
    z.re = (D*H+(2*(k:ℝ)+1)*Real.pi^2*(a-1))*t/betaClockNorm H ∧
    z.im = (D*Real.pi-(2*(k:ℝ)+1)*Real.pi*(a-1)*H)*t/betaClockNorm H := by
  simp only [leftBetaFrequency,mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,
    mul_zero,zero_mul,sub_zero,zero_sub,add_zero,zero_add,
    (leftBetaRay_parts H t).1,(leftBetaRay_parts H t).2]
  constructor <;> ring

theorem leftBetaFrequency_re_ge {a D H t : ℝ} (ha : 1 ≤ a) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (ht : 0 ≤ t) (k : ℕ) :
    leftBetaDamping a H t ≤ (leftBetaFrequency a D k (leftBetaRay H t)).re := by
  rw [(leftBetaFrequency_parts a D H t k).1,leftBetaDamping]
  apply div_le_div_of_nonneg_right _ (betaClockNorm_pos H).le
  apply mul_le_mul_of_nonneg_right _ ht
  have P : 0 ≤ D*H := mul_nonneg hD hH
  have Q : 0 ≤ Real.pi^2*(a-1) := by have u := sub_nonneg.mpr ha; positivity
  have K : (1:ℝ) ≤ 2*(k:ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have R := mul_le_mul_of_nonneg_right K Q
  nlinarith only [P,R]

theorem leftBetaFrequency_principal_im {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ≤ 0) (ht : 0 ≤ t) :
    let H := -clock a r
    let D := clock a r-a*clock a⁻¹ r
    let Z := leftBetaFrequency a D 0 (leftBetaRay H t)
    0 ≤ Z.im ∧ Z.im ≤ (441/1000)*leftBetaDamping a H t := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  let ρ := betaClockNorm H
  let δ := D/(a-1)-H
  let Z := leftBetaFrequency a D 0 (leftBetaRay H t)
  let u := (a-1)*Real.pi*t/ρ
  have ap : 0 < a-1 := sub_pos.mpr ha
  have up : 0 ≤ u := div_nonneg (mul_nonneg (mul_nonneg ap.le Real.pi_pos.le) ht)
    (betaClockNorm_pos H).le
  have K : 0 ≤ δ ∧ δ ≤ 83/60 := normalized_clock_gap_bounds ha ha₂ hr hc
  have im : Z.im = δ*u := by
    unfold Z
    rw [(leftBetaFrequency_parts _ _ _ _ _).2]
    simp only [Nat.cast_zero,mul_zero,zero_add,one_mul]
    change (D*Real.pi-Real.pi*(a-1)*H)*t/ρ = δ*u
    unfold δ u
    field_simp [ap.ne',show ρ ≠ 0 from (betaClockNorm_pos H).ne'] <;> ring
  have e : leftBetaDamping a H t = Real.pi*u := by unfold leftBetaDamping u ρ; ring
  have P : (83/60:ℝ) ≤ (441/1000)*Real.pi := by linarith only [Real.pi_gt_d2]
  change 0 ≤ Z.im ∧ Z.im ≤ (441/1000)*leftBetaDamping a H t
  rw [im,e]
  refine ⟨mul_nonneg K.1 up,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right (K.2.trans P) up]

theorem leftBetaFrequency_corrected_wedge {N a r t : ℝ} (hN : 400 ≤ N) (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r < 0) (hH : -clock a r ≤ Real.log (16*N))
    (ht : (N+1/2)/(2*betaClockNorm (-clock a r)) ≤ t) :
    let H := -clock a r
    let D := clock a r-a*clock a⁻¹ r
    let s := leftBetaRay H t
    let z := leftBetaFrequency a D 0 s+2*betaBranchLog a s
    (949/1000:ℝ)*(leftBetaFrequency a D 0 s).re ≤ z.re ∧
      |z.im| ≤ (13/25:ℝ)*z.re := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  let s := leftBetaRay H t
  let Z := leftBetaFrequency a D 0 s
  let L := betaBranchLog a s
  let z := Z+2*L
  let β := leftBetaDamping a H t
  have hH₀ : 0 < H := neg_pos.mpr hc
  obtain ⟨tt,ρ,_⟩ := betaClockNorm_large_ray hN ⟨hH₀.le,hH⟩ ht
  have tp : 0 < t := by linarith
  have sp : 0 < s.re := by
    rw [(leftBetaRay_parts H t).1]
    exact div_pos (mul_pos hH₀ tp) (betaClockNorm_pos H)
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
    ((radius_lt_half_of_clock_nonpos ha.le hr hc.le).trans (by norm_num))).le
  have Re : β ≤ Z.re := leftBetaFrequency_re_ge ha.le Dp hH₀.le tp.le 0
  obtain ⟨I₁,I₂⟩ : 0 ≤ Z.im ∧ Z.im ≤ (441/1000)*β :=
    leftBetaFrequency_principal_im ha ha₂ hr hc.le tp.le
  have La : 2*‖L‖ ≤ a-1 := betaBranchLog_norm_speed ha.le sp
  have βp : 0 ≤ β := div_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg Real.pi)) tp.le) (betaClockNorm_pos H).le
  have Lβ : 2*‖L‖ ≤ (51/1000)*β := by
    apply La.trans
    unfold β leftBetaDamping
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (betaClockNorm_pos _)).mpr
    have P : (1/2:ℝ) ≤ (51/1000)*Real.pi^2 := by
      have p : (314/100:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d2]
      have E := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 314/100) p 2
      linarith only [E]
    have Q := mul_le_mul_of_nonneg_left ρ (sub_nonneg.mpr ha.le)
    have R := mul_le_mul_of_nonneg_right P (mul_nonneg (sub_nonneg.mpr ha.le) tp.le)
    nlinarith only [Q,R]
  have R : (949/1000:ℝ)*Z.re ≤ z.re := by
    have E := (abs_le.mp (abs_re_le_norm L)).1
    dsimp only [z]
    rw [add_re,mul_re,show (2:ℂ).re = (2:ℝ) by norm_num,
      show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero]
    linarith only [Re,E,Lβ]
  refine ⟨R,?_⟩
  have E : |z.im| ≤ (492/1000)*β := by
    unfold z
    rw [add_im,mul_im,show (2:ℂ).re = (2:ℝ) by norm_num,
      show (2:ℂ).im = 0 by norm_num,zero_mul,add_zero]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg I₁,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [I₂,Lβ,mul_le_mul_of_nonneg_left (abs_im_le_norm L) (by norm_num : (0:ℝ) ≤ 2)]
  exact E.trans (by
    linarith only [βp,Re,mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ) ≤ 13/25)])

end GLZ.WaveNodes
