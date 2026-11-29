module

public import GLZ.BetaRightIntegral
public import GLZ.BetaRightHighProjection
public import GLZ.RadialHalfPower
public import GLZ.GammaRadialTail

/-! On the common ray the exact two-wave formula becomes a positive
Gamma radial mass times the specified phase and the projected amplitude. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.AlternatingPoisson GLZ.GammaExpectation

noncomputable def rightBetaRadialConstant (a r : ℝ) : ℝ :=
  betaScaledDensityLeading (betaParameter a r)*Real.sqrt Real.pi*(1+a)^(-(1/2):ℝ)

theorem rightBetaRadialConstant_pos {a r : ℝ} (ha : 0 < a) (hg : betaParameter a r ∈ Icc (0:ℝ) 1) :
    0 < rightBetaRadialConstant a r := by
  unfold rightBetaRadialConstant
  have h := (by norm_num : (0:ℝ) < 1/2).trans_le (betaScaledDensityLeading_lower hg)
  exact mul_pos (mul_pos h (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.rpow_pos_of_pos (by positivity) _)

noncomputable def rightBetaNormalizedAt (a r sign b : ℝ) (s : ℂ) : ℂ :=
  betaSectorNormalized (betaParameter a r) (((1+a:ℝ):ℂ)*s) rightBetaTimeDirection*
    Complex.exp ((sign:ℂ)*rightBetaLog a s+rightBetaCommonLog (1+a) s)*rightBetaPeriodicDamping b s

private theorem betaSectorLaplace_eq_normalized {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {ζ z : ℂ} (hn : ζ ≠ 0) :
    betaSectorLaplace g ζ z =
      ((betaScaledDensityLeading g*Real.sqrt Real.pi:ℝ):ℂ)/ζ^(1/2:ℂ)*betaSectorNormalized g ζ z := by
  have h : 0 < betaScaledDensityLeading g :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (betaScaledDensityLeading_lower hg)
  have GN := ofReal_ne_zero.mpr (mul_pos h (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  have zn : ζ^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hn
  unfold betaSectorLaplace betaSectorNormalized
  field_simp [GN,zn]

theorem rightBeta_radial_density {a r sign b : ℝ} (ha : 0 < a) (hg : betaParameter a r ∈ Icc (0:ℝ) 1)
    {z W : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    z^(N+1)*rotatedIntegrand (rightBetaRotationAmplitude a r sign b) N W z t =
      ((rightBetaRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z*
        (((t^(shape N-1):ℝ):ℂ)*Complex.exp (-(W*z)*(t:ℂ))*rightBetaNormalizedAt a r sign b (z*(t:ℂ))) := by
  let g := betaParameter a r
  let B := (1+a:ℝ)
  let s := z*(t:ℂ)
  let ζ := (B:ℂ)*s
  let A := betaScaledDensityLeading g*Real.sqrt Real.pi
  let M := betaSectorNormalized g ζ rightBetaTimeDirection
  let E := Complex.exp ((sign:ℂ)*rightBetaLog a s+rightBetaCommonLog B s)
  let G := rightBetaPeriodicDamping b s
  let F := Complex.exp (-(W*z)*(t:ℂ))
  let Q := ((t^(shape N-1):ℝ):ℂ)
  let P := halfPowerCarrier N z
  have bp : 0 < B := by unfold B; positivity
  have zn : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have ζn : ζ ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr bp.ne') (mul_ne_zero zn (ofReal_ne_zero.mpr ht.ne'))
  have K := radial_half_power_eq hz bp ht N
  change z^(N+1)*(t:ℂ)^N/ζ^(1/2:ℂ) = ((B^(-(1/2):ℝ)*t^(shape N-1):ℝ):ℂ)*P at K
  have J : z^(N+1)*(t:ℂ)^N*betaSectorLaplace g ζ rightBetaTimeDirection =
      ((rightBetaRadialConstant a r:ℝ):ℂ)*P*Q*M := by
    rw [betaSectorLaplace_eq_normalized hg ζn]
    calc
      _ = (A:ℂ)*(z^(N+1)*(t:ℂ)^N/ζ^(1/2:ℂ))*M := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [K]; simp only [rightBetaRadialConstant,A,B,Q,g,ofReal_mul]; ring
  change z^(N+1)*((t:ℂ)^N*F*((E*betaSectorLaplace g ζ rightBetaTimeDirection)*G)) =
    ((rightBetaRadialConstant a r:ℝ):ℂ)*P*(Q*F*(M*E*G))
  calc
    _ = (z^(N+1)*(t:ℂ)^N*betaSectorLaplace g ζ rightBetaTimeDirection)*(F*E*G) := by ring
    _ = _ := by rw [J]; ring

private theorem rightBeta_slow_rate {a r : ℝ} {s : ℂ} :
    ((a:ℂ)*frequency (-clock a⁻¹ r) 0)*s =
      frequency (-clock a r) 0*s+leftBetaFrequency a (clock a r-a*clock a⁻¹ r) 0 s := by
  have f := leftBetaRay_slow_frequency a r s 0
  norm_num at f
  linear_combination f

theorem rightBeta_single_radial {N : ℕ} (hN : 2 ≤ N) {a r sign b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : betaParameter a r ∈ Icc (0:ℝ) 1)
    {z W : ℂ} (hz : ‖z‖ = 1) (hzw : z ∈ rightBetaWindow) (hW : 0 < (W*z).re) :
    let A := ((rightBetaRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z
    let F (t : ℝ) := (gammaRadialWeight (shape N) (W*z).re t:ℂ)*
      (Complex.exp (-(I*((W*z).im:ℂ))*(t:ℂ))*rightBetaNormalizedAt a r sign b (z*(t:ℂ)))
    IntegrableOn F (Ioi 0) ∧
      rotatedLaplace (rightBetaRotationAmplitude a r sign b) N W z = A*(∫ t in Ioi (0:ℝ), F t) := by
  let A := ((rightBetaRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z
  let F (t : ℝ) := (gammaRadialWeight (shape N) (W*z).re t:ℂ)*
    (Complex.exp (-(I*((W*z).im:ℂ))*(t:ℂ))*rightBetaNormalizedAt a r sign b (z*(t:ℂ)))
  let G := rotatedIntegrand (rightBetaRotationAmplitude a r sign b) N W z
  have An : A ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (rightBetaRadialConstant_pos ha hg).ne')
    (Complex.exp_ne_zero _)
  have H : EqOn (fun t => z^(N+1)*G t) (fun t => A*F t) (Ioi (0:ℝ)) := by
    intro t ht
    change z^(N+1)*G t = A*F t
    rw [show z^(N+1)*G t = _ from rightBeta_radial_density ha hg hz ht N]
    have E : -(W*z)*(t:ℂ) = ((-(W*z).re*t:ℝ):ℂ)+ -(I*((W*z).im:ℂ))*(t:ℂ) := by
      conv_lhs => rw [← re_add_im (W*z)]
      push_cast
      ring
    rw [E,Complex.exp_add,← ofReal_exp]
    unfold F gammaRadialWeight
    rw [ofReal_mul]
    ring
  have iG : IntegrableOn G (Ioi 0) := rightBetaRotation_integrable ha hb hg hN hzw hW
  have iZG : IntegrableOn (fun t => z^(N+1)*G t) (Ioi 0) := iG.const_mul _
  have iAF := iZG.congr_fun H measurableSet_Ioi
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr An) F).mp iAF
  · change z^(N+1)*(∫ t in Ioi (0:ℝ), G t) = A*(∫ t in Ioi (0:ℝ), F t)
    rw [← integral_const_mul,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi H

theorem rightBeta_coupled_radial {N : ℕ} (hN : 2 ≤ N) {a r : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ε : ℂ) :
    let h := clock a r
    let z := leftBetaRay (-h) 1
    let ρ := betaClockNorm (-h)
    let W := frequency (-h) 0
    let V := (a:ℂ)*frequency (-clock a⁻¹ r) 0
    let G (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*rightBetaProjectionAmplitude a r t ε
    IntegrableOn G (Ioi 0) ∧
      rotatedLaplace (rightBetaRotationAmplitude a r 1 1) N W z+
        ε*rotatedLaplace (rightBetaRotationAmplitude a r (-1) a) N V z =
        ((rightBetaRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z*(∫ t in Ioi (0:ℝ), G t) := by
  let h := clock a r
  let z := leftBetaRay (-h) 1
  let ρ := betaClockNorm (-h)
  let W := frequency (-h) 0
  let V := (a:ℂ)*frequency (-clock a⁻¹ r) 0
  let A := ((rightBetaRadialConstant a r:ℝ):ℂ)*halfPowerCarrier N z
  let F := rotatedIntegrand (rightBetaRotationAmplitude a r 1 1) N W z
  let S := rotatedIntegrand (rightBetaRotationAmplitude a r (-1) a) N V z
  let Q (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*rightBetaProjectionAmplitude a r t ε
  have ap := zero_lt_one.trans ha
  have hg := rightBeta_parameter_mem ha.le hr hc
  have zM := rightBetaRay_mem_window hc
  have zw : W*z = (ρ:ℂ) := leftBetaRay_carrier (-h)
  have wz : 0 < (W*z).re := by rw [zw,ofReal_re]; exact betaClockNorm_pos _
  have vz : 0 < (V*z).re := by
    rw [rightBeta_slow_rate,add_re]
    have b := (rightBeta_principal_frequency ha ha₂ hr hc (t := 1) (by norm_num)).1
    exact add_pos_of_pos_of_nonneg wz (le_trans (by positivity) b)
  have iF₀ : IntegrableOn F (Ioi 0) := rightBetaRotation_integrable ap one_pos hg hN zM wz
  have iS₀ : IntegrableOn S (Ioi 0) := rightBetaRotation_integrable ap ap hg hN zM vz
  have iF : IntegrableOn (fun t => z^(N+1)*F t) (Ioi 0) := iF₀.const_mul _
  have iS : IntegrableOn (fun t => ε*(z^(N+1)*S t)) (Ioi 0) := (iS₀.const_mul _).const_mul _
  have eF : z^(N+1)*(∫ t in Ioi (0:ℝ), F t) = ∫ t in Ioi (0:ℝ), z^(N+1)*F t := by
    rw [integral_const_mul]
  have eS : ε*(z^(N+1)*(∫ t in Ioi (0:ℝ), S t)) = ∫ t in Ioi (0:ℝ), ε*(z^(N+1)*S t) := by
    simp only [integral_const_mul]
  have An : A ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (rightBetaRadialConstant_pos ap hg).ne')
    (Complex.exp_ne_zero _)
  suffices H : EqOn (fun t => z^(N+1)*F t+ε*(z^(N+1)*S t)) (fun t => A*Q t) (Ioi (0:ℝ)) by
    have iSum : IntegrableOn (fun t => z^(N+1)*F t+ε*(z^(N+1)*S t)) (Ioi 0) := iF.add iS
    have iAQ := iSum.congr_fun H measurableSet_Ioi
    constructor
    · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr An) Q).mp iAQ
    · change z^(N+1)*(∫ t in Ioi (0:ℝ), F t)+ε*(z^(N+1)*(∫ t in Ioi (0:ℝ), S t)) = A*_
      rw [eF,eS,← integral_add iF iS,← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi H
  intro t ht
  change z^(N+1)*F t+ε*(z^(N+1)*S t) = A*Q t
  have ht : 0 < t := ht
  let s := leftBetaRay (-h) t
  let L := rightBetaLog a s
  let K := rightBetaCommonLog (1+a) s
  let Z := leftBetaFrequency a (h-a*clock a⁻¹ r) 0 s
  let M := betaSectorNormalized (betaParameter a r) (((1+a:ℝ):ℂ)*s) rightBetaTimeDirection
  let G := rightBetaPeriodicDamping 1 s
  let H := rightBetaPeriodicDamping a s
  have hn : ‖z‖ = 1 := norm_leftBetaRay (by norm_num)
  have e : z*(t:ℂ) = s := leftBetaRay_mul_real (-h) t
  have Rf : Complex.exp (-(W*z)*(t:ℂ)) = (Real.exp (-ρ*t):ℂ) := by
    rw [zw,← ofReal_neg,← ofReal_mul,← ofReal_exp]
  have Rv : Complex.exp (-(V*z)*(t:ℂ)) = (Real.exp (-ρ*t):ℂ)*Complex.exp (-Z) := by
    have x : W*s = (ρ:ℂ)*(t:ℂ) := by rw [← e,← mul_assoc,zw]
    have v : V*s = W*s+Z := rightBeta_slow_rate
    have E : -(V*z)*(t:ℂ) = ((-ρ*t:ℝ):ℂ)+ -Z := by
      rw [← neg_mul,mul_assoc,e,neg_mul,v,x]
      push_cast
      ring
    rw [E,Complex.exp_add,← ofReal_exp]
  rw [show z^(N+1)*F t = _ from rightBeta_radial_density ap hg hn ht N,
    show z^(N+1)*S t = _ from rightBeta_radial_density ap hg hn ht N,Rf,Rv,e]
  unfold Q gammaRadialWeight rightBetaProjectionAmplitude rightBetaFastNormalized rightBetaCorrectedGap
    rightBetaGap rightBetaNormalizedAt
  simp only [ofReal_mul,ofReal_one,one_mul,ofReal_neg,neg_mul]
  change A*(((t^(shape N-1):ℝ):ℂ)*(Real.exp (-(ρ*t)):ℂ)*(M*Complex.exp (L+K)*G))+
      ε*(A*(((t^(shape N-1):ℝ):ℂ)*(((Real.exp (-(ρ*t)):ℝ):ℂ)*Complex.exp (-Z))*
        (M*Complex.exp (-L+K)*H))) =
    A*(((t^(shape N-1):ℝ):ℂ)*(Real.exp (-(ρ*t)):ℂ)*
      (M*Complex.exp (L+K)*(G+ε*Complex.exp (-(Z+2*L))*H)))
  have C : Complex.exp (L+K)*Complex.exp (-(Z+2*L)) = Complex.exp (-Z)*Complex.exp (-L+K) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  linear_combination -(A*((t^(shape N-1):ℝ):ℂ)*(Real.exp (-(ρ*t)):ℂ)*M*ε*H)*C

end GLZ.WaveNodes
