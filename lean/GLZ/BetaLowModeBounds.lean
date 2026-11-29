module

public import GLZ.BetaLeftAmplitudeBounds
public import GLZ.BinetArc

/-! Radial bounds near zero retain the speed difference when the two
waves nearly cancel at odd order. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.Binet

private theorem branchLog_exp_ray_bounds {a H t : ℝ}
    (ha : 1 ≤ a) (hH : 0 < H) (ht : 0 < t) :
    let L := betaBranchLog a (leftBetaRay H t)
    ‖Complex.exp L‖ ≤ 9 ∧ ‖Complex.exp (-L)‖ ≤ 27*max 1 (t^(-1/2:ℝ)) := by
  let s := leftBetaRay H t
  have sp : 0 < s.re := leftBetaRay_re_pos hH ht
  have si : 0 ≤ s.im := by
    rw [(leftBetaRay_parts H t).2]
    exact div_nonneg (mul_nonneg Real.pi_pos.le ht.le) (betaClockNorm_pos H).le
  have θ₀ : 0 ≤ s.arg := arg_nonneg_iff.mpr si
  have θU := (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl sp))).2
  have E : angularBinetPoint t s.arg = s := by
    unfold angularBinetPoint
    rw [← norm_leftBetaRay ht.le]
    exact norm_mul_exp_arg_mul_I s
  simpa only [E,betaBranchLog] using angularStirlingLog_ratio_bound ha ht ⟨θ₀,θU.le⟩ θU

theorem norm_leftBetaMode_low_le {a r t ε : ℝ}
    (ha : 1 < a) (hr : 0 < r) (hc : clock a r < 0) (ht : 0 < t) (hε : ε = 1 ∨ ε = -1)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4)
    (k : ℕ) :
    let H := -clock a r
    ‖leftBetaMode a r H t ε k‖ ≤ (2+4/Real.sqrt t)*
      (if ε = -1 ∧ a ≤ 2 then (a-1)*(2+6*t*(H+2+(2*(k:ℝ)+1)*Real.pi))
       else 36*max 1 (t^(-1/2:ℝ))) := by
  let H := -clock a r
  let s := leftBetaRay H t
  let D := clock a r-a*clock a⁻¹ r
  let Z := leftBetaFrequency a D k s
  let L := betaBranchLog a s
  let μ := normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s)
  let K := 2*(k:ℝ)+1
  have ap := sub_pos.mpr ha
  have hH : 0 < H := neg_pos.mpr hc
  have sp := leftBetaRay_re_pos hH ht
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
    ((radius_lt_half_of_clock_nonpos ha.le hr hc.le).trans (by norm_num))).le
  have βp : 0 ≤ leftBetaDamping a H t := by
    unfold leftBetaDamping
    exact div_nonneg (mul_nonneg (mul_nonneg ap.le (sq_nonneg _)) ht.le) (betaClockNorm_pos H).le
  have Zp : 0 ≤ Z.re := βp.trans (leftBetaFrequency_re_ge ha.le Dp hH.le ht.le k)
  have μU : ‖μ‖ ≤ 2+4/Real.sqrt t := norm_leftBetaAmplitude_le ha hr hc ht V V₀
  have E : leftBetaMode a r H t ε k =
      μ*(Complex.exp L+(ε:ℂ)*Complex.exp (-L)*Complex.exp (-Z)) := by
    unfold leftBetaMode
    change μ*Complex.exp L*(1+(ε:ℂ)*Complex.exp (-(Z+2*L))) = _
    have e : Complex.exp L*Complex.exp (-(Z+2*L)) = Complex.exp (-L)*Complex.exp (-Z) := by
      rw [← Complex.exp_add,← Complex.exp_add]
      congr 1
      ring
    linear_combination μ*(ε:ℂ)*e
  change ‖leftBetaMode a r H t ε k‖ ≤ (2+4/Real.sqrt t)*_
  rw [E,norm_mul]
  apply mul_le_mul μU _ (norm_nonneg _) (by positivity)
  by_cases c : ε = -1 ∧ a ≤ 2
  · rw [if_pos c,c.1,ofReal_neg,ofReal_one,neg_mul,one_mul,neg_mul,← sub_eq_add_neg]
    have p : 2*‖L‖ ≤ a-1 := betaBranchLog_norm_speed ha.le sp
    have La : ‖L‖ ≤ 1 := by linarith only [p,c.2]
    have nLa : ‖-L‖ ≤ 1 := by rw [norm_neg]; exact La
    have U : ‖Complex.exp (-L)‖ ≤ 3 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr ((re_le_norm _).trans nLa)).trans Real.exp_one_lt_three.le
    have W : ‖Complex.exp L-Complex.exp (-L)‖ ≤ 2*(a-1) := by
      rw [show Complex.exp L-Complex.exp (-L) =
        (Complex.exp L-1)-(Complex.exp (-L)-1) by ring]
      apply (norm_sub_le _ _).trans
      have b := add_le_add (Complex.norm_exp_sub_one_le La) (Complex.norm_exp_sub_one_le nLa)
      rw [norm_neg] at b
      linarith only [p,b]
    have Kp : 0 ≤ K := by unfold K; positivity
    have J : D ≤ (a-1)*(H+2) := by
      have z := (normalized_clock_gap_bounds ha c.2 hr hc.le).2
      have q : D/(a-1) ≤ H+2 := by linarith only [z]
      exact ((div_le_iff₀ ap).mp q).trans_eq (by ring)
    have ZU : ‖Z‖ ≤ (a-1)*t*(H+2+K*Real.pi) := by
      unfold Z leftBetaFrequency
      rw [norm_mul,norm_leftBetaRay ht.le]
      apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht.le).trans
      rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_of_nonneg Dp]
      rw [show (2*(k:ℝ)+1)*Real.pi*(a-1) = K*Real.pi*(a-1) by rfl,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg Kp Real.pi_pos.le) ap.le)]
      exact (mul_le_mul_of_nonneg_right (add_le_add_left J (K*Real.pi*(a-1))) ht.le).trans_eq (by ring)
    have J₀ : ‖1-Complex.exp (-Z)‖ ≤ 2*((a-1)*t*(H+2+K*Real.pi)) :=
      ((norm_one_sub_exp_neg_le Zp).trans (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left ZU (by norm_num))
    rw [show Complex.exp L-Complex.exp (-L)*Complex.exp (-Z) =
      (Complex.exp L-Complex.exp (-L))+Complex.exp (-L)*(1-Complex.exp (-Z)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact (add_le_add W (mul_le_mul U J₀ (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  · rw [if_neg c]
    obtain ⟨E,L'⟩ := branchLog_exp_ray_bounds ha.le hH ht
    have U : ‖Complex.exp (-Z)‖ ≤ 1 := by
      rw [Complex.norm_exp,neg_re,Real.exp_le_one_iff]
      exact neg_nonpos.mpr Zp
    have q : ‖(ε:ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,q,one_mul]
    have j := mul_le_mul L' U (norm_nonneg _) (by positivity)
    have M := le_max_left (1:ℝ) (t^(-1/2:ℝ))
    linarith only [E,j,M]

end GLZ.WaveNodes
