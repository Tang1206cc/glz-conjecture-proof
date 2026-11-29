module

public import GLZ.BetaRadialCarrier
public import GLZ.BetaLeftHighModes
public import GLZ.LaplaceRayNormSeries

/-! The two speeds can be summed inside each radial integral. Their
relative exponential and exact parity remain in the integrand. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson

noncomputable def centeredSpeed (N : ℕ) (b v : ℝ) : ℝ :=
  v^N*Real.exp (betaConstantLog b)

noncomputable def leftBetaDensity (N : ℕ) (a r H : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ((t^(shape N-1)*Real.exp (-betaClockNorm H*t):ℝ):ℂ)*
    leftBetaWeightedMode a r H t ((-1:ℝ)^N) k

theorem leftBeta_clock_gap_pos {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (h : clock a r ≤ 0) :
    0 < clock a r-a*clock a⁻¹ r :=
  clock_gap_pos ha hr ((radius_lt_half_of_clock_nonpos ha.le hr h).trans (by norm_num))

theorem leftBeta_slow_clock_neg {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (h : clock a r < 0) :
    clock a⁻¹ r < 0 := by
  by_contra! hn
  linarith only [h,leftBeta_clock_gap_pos ha hr h.le,mul_nonneg (zero_le_one.trans ha.le) hn]

theorem leftBetaFast_rate (H : ℝ) (k : ℕ) :
    (frequency H ((-((k:ℤ)):ℤ):ℝ)*leftBetaRay H 1).re =
      betaClockNorm H+leftBetaRayRate H 1*(k:ℝ) := by
  rw [leftBetaRay_mode_factor]
  simp only [sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    sub_zero,zero_add,mul_one,(leftBetaRay_parts H 1).2]
  unfold leftBetaRayRate
  ring

theorem leftBeta_rotated_rates {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hc : clock a r < 0) :
    let H := -clock a r
    let S := leftBetaRay H 1
    let d := min (betaClockNorm H) (leftBetaRayRate H 1)
    0 < d ∧ 0 < S.re ∧ 0 < ((a:ℂ)*S).re ∧
      (∀ k : ℕ, d*((k:ℝ)+1) ≤ (frequency H ((-((k:ℤ)):ℤ):ℝ)*S).re) ∧
      (∀ k : ℕ, d*((k:ℝ)+1) ≤ (frequency (-clock a⁻¹ r) ((-((k:ℤ)):ℤ):ℝ)*((a:ℂ)*S)).re) := by
  let H := -clock a r
  let S := leftBetaRay H 1
  let d := min (betaClockNorm H) (leftBetaRayRate H 1)
  have Hp : 0 < H := neg_pos.mpr hc
  have Sp : 0 < S.re := leftBetaRay_re_pos Hp (by norm_num)
  have ap : 0 < a := zero_lt_one.trans ha
  have dp : 0 < d := lt_min (betaClockNorm_pos H) (by
    unfold leftBetaRayRate
    exact div_pos (by positivity) (betaClockNorm_pos H))
  have h₀ (k : ℕ) : d*((k:ℝ)+1) ≤ (frequency H ((-((k:ℤ)):ℤ):ℝ)*S).re := by
    rw [leftBetaFast_rate]
    have x : d ≤ betaClockNorm H := min_le_left _ _
    have y := mul_le_mul_of_nonneg_right (min_le_right (betaClockNorm H) (leftBetaRayRate H 1))
      (Nat.cast_nonneg (α := ℝ) k)
    linarith only [x,y]
  refine ⟨dp,Sp,?_,h₀,?_⟩
  · simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ap Sp
  · intro k
    rw [leftBetaRay_slow_frequency,add_re]
    have P := leftBetaFrequency_re_ge ha.le (leftBeta_clock_gap_pos ha hr hc.le).le Hp.le
      (by norm_num : (0:ℝ) ≤ 1) k
    have Q : 0 ≤ leftBetaDamping a H 1 := by
      unfold leftBetaDamping
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)) zero_le_one)
        (betaClockNorm_pos H).le
    exact (h₀ k).trans (le_add_of_nonneg_right (Q.trans P))

theorem leftBeta_pair_density {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hc : clock a r < 0) {t : ℝ} (ht : 0 < t) (N k : ℕ) :
    let H := -clock a r
    let S := leftBetaRay H 1
    let F := rotatedIntegrand (centeredCoeff a r) N (frequency H ((-((k:ℤ)):ℤ):ℝ)) S
    let G := rotatedIntegrand (centeredCoeff a⁻¹ r) N
      (frequency (-clock a⁻¹ r) ((-((k:ℤ)):ℤ):ℝ)) ((a:ℂ)*S)
    (centeredSpeed N a (a/(a-1)):ℂ)*S^(N+1)*F t+
      (centeredSpeed N a⁻¹ (-(1/(a-1))):ℂ)*((a:ℂ)*S)^(N+1)*G t =
      ((centeredSpeed N a (a/(a-1))*leftBetaRadialConstant a r:ℝ):ℂ)*leftBetaCarrier N H*
        leftBetaDensity N a r H k t := by
  let H := -clock a r
  let S := leftBetaRay H 1
  let s := leftBetaRay H t
  let W := frequency H ((-((k:ℤ)):ℤ):ℝ)
  let V := frequency (-clock a⁻¹ r) ((-((k:ℤ)):ℤ):ℝ)
  let D := clock a r-a*clock a⁻¹ r
  let Z := leftBetaFrequency a D k s
  let L := betaBranchLog a s
  let μ := normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s)
  let Q := (((2*(k:ℝ)*Real.pi:ℝ):ℂ))*I*s
  let C := (centeredSpeed N a (a/(a-1)):ℂ)
  let C' := (centeredSpeed N a⁻¹ (-(1/(a-1))):ℂ)
  let η := (-1:ℂ)^N
  let R := (leftBetaRadialConstant a r:ℂ)*leftBetaCarrier N H
  let m := shape N
  let ρ := betaClockNorm H
  have ap : 0 < a := zero_lt_one.trans ha
  have Hp : 0 < H := neg_pos.mpr hc
  have e : S*(t:ℂ) = s := leftBetaRay_mul_real H t
  have ep : ((a:ℂ)*S)*(t:ℂ) = (a:ℂ)*s := by rw [mul_assoc,e]
  have Zmul : leftBetaFrequency a D k S*(t:ℂ) = Z := by
    unfold leftBetaFrequency Z
    rw [mul_assoc,e]
    rfl
  have wf : -(W*S)*(t:ℂ) = -((ρ*t:ℝ):ℂ)+Q := by
    rw [neg_mul, mul_assoc,e,leftBetaRay_mode_factor]
    unfold Q
    ring
  have wg : -(V*((a:ℂ)*S))*(t:ℂ) = -((ρ*t:ℝ):ℂ)+Q-Z := by
    rw [leftBetaRay_slow_frequency,neg_add_rev,add_mul,wf,neg_mul,Zmul]
    ring
  have speed : C'*((a:ℂ)*S)^(N+1) = η*(C*S^(N+1)) := by
    unfold C C' centeredSpeed
    simp only [ofReal_mul,ofReal_pow,ofReal_exp]
    exact centerBeta_pair_prefactors ap N S
  have c := leftBeta_radial_carrier_eq ha Hp ht N r
  change S^(N+1)*(t:ℂ)^N*commonBetaFactor a r s = R*((t^(m-1):ℝ):ℂ)*μ at c
  have f : Complex.exp L*Complex.exp (-(Z+2*L)) = Complex.exp (-Z)*Complex.exp (-L) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  change C*S^(N+1)*rotatedIntegrand (centeredCoeff a r) N W S t+
    C'*((a:ℂ)*S)^(N+1)*rotatedIntegrand (centeredCoeff a⁻¹ r) N V ((a:ℂ)*S) t =
    ((centeredSpeed N a (a/(a-1))*leftBetaRadialConstant a r:ℝ):ℂ)*leftBetaCarrier N H*
      leftBetaDensity N a r H k t
  rw [speed,rotatedIntegrand,rotatedIntegrand,wf,wg,e,ep,
    centeredCoeff_fast_factor,centeredCoeff_slow_factor ap hr.le]
  have G : Complex.exp (-((ρ*t:ℝ):ℂ)+Q-Z) =
      ((Real.exp (-ρ*t):ℝ):ℂ)*Complex.exp Q*Complex.exp (-Z) := by
    rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add,← ofReal_neg,← ofReal_exp,neg_mul]
  have F : Complex.exp (-((ρ*t:ℝ):ℂ)+Q) =
      ((Real.exp (-ρ*t):ℝ):ℂ)*Complex.exp Q := by
    rw [Complex.exp_add,← ofReal_neg,← ofReal_exp,neg_mul]
  change C*S^(N+1)*((t:ℂ)^N*Complex.exp (-((ρ*t:ℝ):ℂ)+Q)*(Complex.exp L*commonBetaFactor a r s))+
    η*(C*S^(N+1))*((t:ℂ)^N*Complex.exp (-((ρ*t:ℝ):ℂ)+Q-Z)*
      (Complex.exp (-L)*commonBetaFactor a r s)) = _
  rw [F,G]
  have D₀ : ((centeredSpeed N a (a/(a-1))*leftBetaRadialConstant a r:ℝ):ℂ)*leftBetaCarrier N H*
      leftBetaDensity N a r H k t =
      C*R*((t^(m-1):ℝ):ℂ)*((Real.exp (-ρ*t):ℝ):ℂ)*
        Complex.exp Q*(μ*Complex.exp L*(1+η*Complex.exp (-(Z+2*L)))) := by
    have e₀ : leftBetaDensity N a r H k t =
        (↑(t^(m-1)*Real.exp (-ρ*t)) : ℂ)*
          (Complex.exp Q*(μ*Complex.exp L*(1+(((-1:ℝ)^N:ℝ):ℂ)*Complex.exp (-(Z+2*L))))) := rfl
    rw [e₀]
    unfold R C η
    simp only [ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one]
    ring
  rw [D₀]
  calc
    _ = S^(N+1)*(t:ℂ)^N*commonBetaFactor a r s*
      (C*((Real.exp (-ρ*t):ℝ):ℂ)*Complex.exp Q*
        (Complex.exp L+η*Complex.exp (-Z)*Complex.exp (-L))) := by ring
    _ = _ := by
      rw [c]
      linear_combination -(C*R*((t^(m-1):ℝ):ℂ)*((Real.exp (-ρ*t):ℝ):ℂ)*
        Complex.exp Q*μ*η)*f

end GLZ.WaveNodes
