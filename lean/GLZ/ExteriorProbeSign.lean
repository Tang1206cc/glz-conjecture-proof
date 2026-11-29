module

public import GLZ.ExteriorGammaProjection
public import GLZ.BarnesSaddleSign

/-! The positive exterior Gamma projection determines the alternating
sign of the pencil at every large-modulus integer-clock probe. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.ExteriorGamma GLZ.NegativeClock GLZ.GammaExpectation GLZ.PositivePhase

theorem negative_probe_sign_exterior {N j : ℕ} (hN : 400 ≤ N) (hj : cut N < j) (hjN : j ≤ N)
    {a : ℝ} (ha : 1 < a) (hh : 1 ≤ clock a (probe N a ha j)) (hr₂ : a/2 ≤ probe N a ha j) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(probe N a ha j)) := by
  let r := probe N a ha j
  let κ := Real.sqrt (a/r)
  let A := a-1
  let B := 1-a⁻¹
  let b := κ/A
  let c := a/A^2
  let h := clock a r
  let ρ := (κ*a⁻¹)*betaClockNorm h
  let z := leftBetaRay h 1
  let V := realExteriorRate B A b
  let W := realExteriorRate A B b
  let F := realExteriorMoment B A b N
  let S := realExteriorMoment A B b N
  let ε := (-1:ℂ)^N
  let C := exteriorRadialConstant ((A+B)*b)
  let G (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*exteriorPairAmplitude A B b z t ε
  let J := ∫ t in Ioi (0:ℝ), G t
  let x := -(c/b^2)
  let y := -(b^2/c)
  let d := y^2*(x-1)^(2*N+1)
  let T := b^N*reflectionConstant A B b
  have ap := zero_lt_one.trans ha
  have rp : 0 < r := probe_pos N j ha
  have Ap : 0 < A := sub_pos.mpr ha
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have cp : 0 < c := div_pos ap (pow_pos Ap _)
  have kp : 0 < κ := Real.sqrt_pos.mpr (div_pos ap rp)
  have k₂ : κ^2 = a/r := Real.sq_sqrt (div_pos ap rp).le
  have hk₂ : κ^2 ≤ 2 := by rw [k₂]; exact (div_le_iff₀ rp).mpr (by linarith only [hr₂])
  have kr : a/κ^2 = r := by rw [k₂]; field_simp [ap.ne',rp.ne']
  have bp : 0 < b := div_pos kp Ap
  have hp : 0 < h := zero_lt_one.trans_le hh
  have hs : 1 ≤ clock a (a/κ^2) := by rw [kr]; exact hh
  have zp : 0 < z.re := leftBetaRay_re_pos hp (by norm_num)
  have zn : ‖z‖ = 1 := norm_leftBetaRay (by norm_num)
  have ρp : 0 < ρ := mul_pos (mul_pos kp (inv_pos.mpr ap)) (betaClockNorm_pos _)
  have ν : 2 ≤ N := by omega
  have Cp : 0 < C := exteriorRadialConstant_pos _
  have Tp : 0 < T := mul_pos (pow_pos bp _) (reflectionConstant_pos Ap Bp bp)
  have He : ε = 1 ∨ ε = -1 := by rcases Nat.even_or_odd N with H|H; exact Or.inl H.neg_one_pow; exact Or.inr H.neg_one_pow
  have Vf : V*z = (ρ:ℂ) := by
    have H := exterior_fast_rate_on_ray ha kp
    dsimp only at H
    rw [kr] at H
    exact H
  have Vp : 0 < V.re := by
    have H := (exteriorRealRates_eq ha kp).1
    rw [kr] at H
    change V = _ at H
    rw [H]
    simpa only [mul_re,sub_re,ofReal_re,ofReal_im,I_re,mul_zero,zero_mul,sub_zero] using mul_pos (mul_pos kp (inv_pos.mpr ap)) hp
  have Wp : 0 < W.re := by
    have H := (exteriorRealRates_eq ha kp).2
    change W = _ at H
    rw [H]
    simpa only [mul_re,sub_re,ofReal_re,ofReal_im,I_re,mul_zero,zero_mul,sub_zero] using exterior_slow_rate_pos ha kp hk₂
  have Ws : 0 < (W*z).re := by
    have E : W-V = exteriorGapRate a κ := exterior_real_gap_rate ha kp
    have H : W = V+exteriorGapRate a κ := by rw [← E]; ring
    have q := (exteriorGapRate_sector ha kp hk₂ hs (by norm_num : (0:ℝ) < 1)).1.1
    rw [kr] at q
    change 0 ≤ (exteriorGapRate a κ*z).re at q
    rw [H,add_mul,add_re,Vf,ofReal_re]
    exact add_pos_of_pos_of_nonneg ρp q
  have Q := exterior_real_radial_pair Ap Bp bp ρp ν zn zp Vp Wp Vf Ws ε
  change IntegrableOn G (Ioi 0) ∧ F+ε*S = (C:ℂ)*halfPowerCarrier N z*J at Q
  have Ji : let h := clock a (a/κ^2)
            let ρ := (κ*a⁻¹)*betaClockNorm h
            let z := leftBetaRay h 1
            IntegrableOn (fun t => (gammaRadialWeight (shape N) ρ t:ℂ)*
              exteriorPairAmplitude (a-1) (1-a⁻¹) (κ/(a-1)) z t ε) (Ioi 0) := by
    dsimp only
    rw [kr]
    exact Q.1
  have Jp := exterior_gamma_projection hN ha kp hk₂ hs He Ji
  dsimp only at Jp
  rw [kr] at Jp
  change 0 < J.re at Jp
  have carrier : halfPowerCarrier N z = I*(-1:ℂ)^N*(-1:ℂ)^j :=
    halfPowerCarrier_at_reflected_integer hp (phase_probe_integer hj hjN ha)
  have P : (-1:ℝ)^j*((-1:ℝ)^N*(F+ε*S).im) = C*J.re := by
    rw [Q.2,carrier,signed_barnes_im]
  have parity : S.im+(-1:ℝ)^N*F.im = (-1:ℝ)^N*(F+ε*S).im := by
    unfold ε
    rcases Nat.even_or_odd N with H|H <;> simp [H.neg_one_pow,add_im,add_comm] <;> ring
  have xr : x = -r := by
    unfold x c b
    rw [div_pow]
    have e : (a/A^2)/(κ^2/A^2) = a/κ^2 := by field_simp [Ap.ne',kp.ne']
    rw [e,kr]
  have y₀ : y ≠ 0 := (neg_lt_zero.mpr (div_pos (pow_pos bp 2) cp)).ne
  have d₀ : d < 0 := by
    have x₀ : x-1 < 0 := by rw [xr]; linarith only [rp]
    have E : (x-1)^(2*N+1) < 0 := by
      rw [pow_succ,pow_mul]
      exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero x₀.ne) N) x₀
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero y₀) E
  have H := pencil_eq_exterior_real_continuation ν ha kp hk₂ hs
  change (pencil N c).eval x/d = T*(S.im+(-1:ℝ)^N*F.im) at H
  rw [parity] at H
  have H' := (div_eq_iff d₀.ne).mp H
  change 0 < (-1:ℝ)^(j+1)*(pencil N c).eval (-r)
  rw [← xr,H',pow_succ,mul_neg_one]
  have e : -(-1:ℝ)^j*(T*((-1:ℝ)^N*(F+ε*S).im)*d) =
      (-d)*T*((-1:ℝ)^j*((-1:ℝ)^N*(F+ε*S).im)) := by ring
  rw [e,P]
  exact mul_pos (mul_pos (neg_pos.mpr d₀) Tp) (mul_pos Cp Jp)

end GLZ.WaveNodes
