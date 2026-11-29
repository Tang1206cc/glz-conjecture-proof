module

public import GLZ.BetaPairIntegral
public import GLZ.BetaModeSymmetry

/-! The coupled negative-axis Fourier series is an absolutely
convergent radial integral of paired upper-ray modes. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson

theorem pencil_leftBeta_integral {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 1 < a) (hr : 0 < r) (hc : clock a r < 0) :
    let H := -clock a r
    let F := fun t => ∑' k, leftBetaDensity N a r H k t
    IntegrableOn F (Ioi 0) ∧
      (1+r)^(2*N+1)*(2*(centeredSpeed N a (a/(a-1))*leftBetaRadialConstant a r))*
        (leftBetaCarrier N H*(∫ t in Ioi (0:ℝ), F t)).re =
        -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  let H := -clock a r
  let S := leftBetaRay H 1
  let W (k : ℕ) := frequency H ((-((k:ℤ)):ℤ):ℝ)
  let V (k : ℕ) := frequency (-clock a⁻¹ r) ((-((k:ℤ)):ℤ):ℝ)
  let U := centeredSpeed N a (a/(a-1))
  let R := centeredSpeed N a⁻¹ (-(1/(a-1)))
  let B := U*leftBetaRadialConstant a r
  let C := (B:ℂ)*leftBetaCarrier N H
  let P := (U:ℂ)*S^(N+1)
  let Q := (R:ℂ)*((a:ℂ)*S)^(N+1)
  let d := min (betaClockNorm H) (leftBetaRayRate H 1)
  let f (k : ℕ) := rotatedIntegrand (centeredCoeff a r) N (W k) S
  let g (k : ℕ) := rotatedIntegrand (centeredCoeff a⁻¹ r) N (V k) ((a:ℂ)*S)
  let z (k : ℕ) (t : ℝ) := P*f k t+Q*g k t
  let F (t : ℝ) := ∑' k, leftBetaDensity N a r H k t
  let μ := volume.restrict (Ioi (0:ℝ))
  have ap : 0 < a := zero_lt_one.trans ha
  have am : 0 < a⁻¹ := inv_pos.mpr ap
  have slow := leftBeta_slow_clock_neg ha hr hc
  have p₀ : |betaParameter a r| ≤ 1 := by
    obtain ⟨l,u⟩ := leftBetaParameter_mem ha hr hc.le
    exact (abs_of_nonneg l).trans_le (u.trans (by norm_num))
  have p₁ : |betaParameter a⁻¹ r| ≤ 1 := by rwa [betaParameter_reciprocal ap hr.le]
  obtain ⟨dp,Sp,Sa,hW,hV⟩ : 0 < d ∧ 0 < S.re ∧ 0 < ((a:ℂ)*S).re ∧
    (∀ k : ℕ, d*((k:ℝ)+1) ≤ (W k*S).re) ∧
    (∀ k : ℕ, d*((k:ℝ)+1) ≤ (V k*((a:ℂ)*S)).re) := leftBeta_rotated_rates ha hr hc
  have sum (b : ℝ) (hb : 0 < b) {w : ℕ → ℂ} {s : ℂ} (hs : 0 < s.re)
      (h : ∀ k : ℕ, d*((k:ℝ)+1) ≤ (w k*s).re) :=
    rotatedIntegrand_norm_series (centeredCoeff_differentiableAt (r := r) hb) (norm_centeredCoeff_le hb r)
      (by positivity : 0 ≤ Real.exp (betaGammaBound b)*Real.pi) hN hs dp w h
  obtain ⟨fi,fs⟩ : (∀ k, Integrable (f k) μ) ∧ Summable (fun k => ∫ t, ‖f k t‖ ∂μ) := sum a ap Sp hW
  obtain ⟨gi,gs⟩ : (∀ k, Integrable (g k) μ) ∧ Summable (fun k => ∫ t, ‖g k t‖ ∂μ) := sum a⁻¹ am Sa hV
  have iz (k : ℕ) : Integrable (z k) μ := ((fi k).const_mul P).add ((gi k).const_mul Q)
  have B₀ (k : ℕ) : (∫ t, ‖z k t‖ ∂μ) ≤
      ‖P‖*(∫ t, ‖f k t‖ ∂μ)+‖Q‖*(∫ t, ‖g k t‖ ∂μ) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((fi k).norm.const_mul ‖P‖) ((gi k).norm.const_mul ‖Q‖)]
    apply integral_mono (iz k).norm (((fi k).norm.const_mul ‖P‖).add ((gi k).norm.const_mul ‖Q‖))
    intro t
    change ‖P*f k t+Q*g k t‖ ≤ ‖P‖*‖f k t‖+‖Q‖*‖g k t‖
    simpa only [norm_mul] using norm_add_le (P*f k t) (Q*g k t)
  have zs : Summable (fun k => ∫ t, ‖z k t‖ ∂μ) :=
    ((fs.mul_left ‖P‖).add (gs.mul_left ‖Q‖)).of_norm_bounded (fun k => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact B₀ k)
  have E : (fun t => ∑' k, z k t) =ᵐ[μ] fun t => C*F t := by
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
    have E (k : ℕ) : z k t = C*leftBetaDensity N a r H k t := leftBeta_pair_density ha hr hc ht N k
    simp only [F,E,tsum_mul_left]
  have Cp : C ≠ 0 := by
    have u : 0 < U := by
      unfold U centeredSpeed
      exact mul_pos (pow_pos (div_pos ap (sub_pos.mpr ha)) _) (Real.exp_pos _)
    exact mul_ne_zero (ofReal_ne_zero.mpr (mul_pos u (leftBetaRadialConstant_pos ha)).ne')
      (Complex.exp_ne_zero _)
  have iF : IntegrableOn F (Ioi 0) := by
    have i := (integrable_tsum_of_integral_norm_series iz zs).congr E
    apply (i.const_mul C⁻¹).congr
    exact Filter.Eventually.of_forall (fun t => by
      change C⁻¹*(C*F t) = F t
      rw [← mul_assoc,inv_mul_cancel₀ Cp,one_mul])
  have integrals (k : ℕ) : (∫ t, z k t ∂μ) =
      (U:ℂ)*centeredFourierMode N a r (-(k:ℤ))+
        (R:ℂ)*centeredFourierMode N a⁻¹ r (-(k:ℤ)) := by
    have p (w : ℂ) (hw : d*((k:ℝ)+1) ≤ w.re) : 0 < w.re :=
      (mul_pos dp (by positivity)).trans_le hw
    rw [centeredFourierMode_rotated ap hc N _ Sp (p _ (hW k)),
      centeredFourierMode_rotated am slow N _ Sa (p _ (hV k))]
    change (∫ t, P*f k t+Q*g k t ∂μ) =
      (U:ℂ)*(S^(N+1)*(∫ t, f k t ∂μ))+
        (R:ℂ)*(((a:ℂ)*S)^(N+1)*(∫ t, g k t ∂μ))
    rw [integral_add ((fi k).const_mul _) ((gi k).const_mul _),integral_const_mul,integral_const_mul]
    simp only [P,Q,mul_assoc]
  have IF : (∑' k : ℕ, ((U:ℂ)*centeredFourierMode N a r (-(k:ℤ))+
      (R:ℂ)*centeredFourierMode N a⁻¹ r (-(k:ℤ)))) = C*(∫ t, F t ∂μ) := by
    simp only [← integrals]
    rw [integral_tsum_of_summable_integral_norm iz zs,integral_congr_ae E,integral_const_mul]
  have nInject : Function.Injective (fun k : ℕ => -(k:ℤ)) := by
    intro k j p
    change -(k:ℤ) = -(j:ℤ) at p
    exact_mod_cast neg_injective p
  have su := (centeredFourierMode_summable ap hc hN).comp_injective nInject
  have sv := (centeredFourierMode_summable am slow hN).comp_injective nInject
  change Summable (fun k : ℕ => centeredFourierMode N a r (-(k:ℤ))) at su
  change Summable (fun k : ℕ => centeredFourierMode N a⁻¹ r (-(k:ℤ))) at sv
  have L := pencil_two_centered_fourier ha hr hN hc slow
  simp only [← ofReal_exp,← ofReal_pow,← ofReal_mul] at L
  change (1+r)^(2*N+1)*(
    (U:ℂ)*(∑' k : ℤ, centeredFourierMode N a r k)+
    (R:ℂ)*(∑' k : ℤ, centeredFourierMode N a⁻¹ r k)).re = _ at L
  have L₀ : ((U:ℂ)*(∑' k : ℤ, centeredFourierMode N a r k)+
      (R:ℂ)*(∑' k : ℤ, centeredFourierMode N a⁻¹ r k)).re =
      2*(C*(∫ t, F t ∂μ)).re := by
    have S₀ := (su.mul_left (U:ℂ)).tsum_add (sv.mul_left (R:ℂ))
    change (∑' k : ℕ, ((U:ℂ)*centeredFourierMode N a r (-(k:ℤ))+
        (R:ℂ)*centeredFourierMode N a⁻¹ r (-(k:ℤ)))) =
      (∑' k : ℕ, (U:ℂ)*centeredFourierMode N a r (-(k:ℤ)))+
        (∑' k : ℕ, (R:ℂ)*centeredFourierMode N a⁻¹ r (-(k:ℤ))) at S₀
    rw [← IF,S₀,tsum_mul_left,tsum_mul_left]
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      real_sum_centeredFourierMode ap hc p₀ hN,real_sum_centeredFourierMode am slow p₁ hN]
    ring
  have P₀ : (C*(∫ t, F t ∂μ)).re = B*(leftBetaCarrier N H*(∫ t, F t ∂μ)).re := by
    unfold C
    rw [mul_assoc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  rw [L₀,P₀] at L
  refine ⟨iF,?_⟩
  change (1+r)^(2*N+1)*(2*B)*(leftBetaCarrier N H*(∫ t, F t ∂μ)).re = _
  convert L using 1
  ring

end GLZ.WaveNodes
