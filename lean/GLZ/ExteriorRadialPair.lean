module

public import GLZ.ExteriorRealRay
public import GLZ.BarnesGaussianNormalized
public import GLZ.RadialHalfPower
public import GLZ.GammaRadialTail

/-! The common exterior ray has one positive Gamma weight. The two
normalized amplitudes retain their exact exponential difference. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set MeasureTheory GLZ.WaveNodes GLZ.NegativeClock GLZ.PositivePhase GLZ.GammaExpectation

noncomputable def exteriorRadialConstant (K : ℝ) : ℝ :=
  Real.sqrt (2*Real.pi)*(barnesCurvature K 1)^(-(1/2):ℝ)

theorem exteriorRadialConstant_pos (K : ℝ) : 0 < exteriorRadialConstant K := by
  unfold exteriorRadialConstant barnesCurvature
  positivity

noncomputable def exteriorPairAmplitude (A B b : ℝ) (z : ℂ) (t : ℝ) (ε : ℂ) : ℂ :=
  let w := z*(t:ℂ)
  let Δ := realExteriorRate A B b-realExteriorRate B A b
  barnesGaussianNormalized ((A+B)*b) 1 w*
    (reflectionAmplitude B A b w+ε*Complex.exp (-(Δ*w))*reflectionAmplitude A B b w)

private theorem exterior_radial_density {A B b : ℝ} {N : ℕ} {z : ℂ}
    (hz : ‖z‖ = 1) (hr : 0 < z.re) {t : ℝ} (ht : 0 < t) :
    let W := realExteriorRate A B b
    let K := (A+B)*b
    let w := z*(t:ℂ)
    z^(N+1)*rotatedIntegrand (realExteriorRayAmplitude A B b) N W z t =
      (exteriorRadialConstant K:ℂ)*halfPowerCarrier N z*
        ((t^(shape N-1):ℝ):ℂ)*Complex.exp (-(W*z)*(t:ℂ))*
        (reflectionAmplitude A B b w*barnesGaussianNormalized K 1 w) := by
  let W := realExteriorRate A B b
  let K := (A+B)*b
  let w := z*(t:ℂ)
  let C := barnesCurvature K 1
  let D := (Real.sqrt (2*Real.pi):ℂ)
  let R := reflectionAmplitude A B b w
  let S := barnesGaussianNormalized K 1 w
  let E := Complex.exp (-(W*z)*(t:ℂ))
  have Cp : 0 < C := by unfold C barnesCurvature; positivity
  have wr : 0 < w.re := by
    simpa only [w,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos hr ht
  have J := radial_half_power_eq hz Cp ht N
  change z^(N+1)*(t:ℂ)^N/(((C:ℂ)*w)^(1/2:ℂ)) =
    ((C^(-(1/2):ℝ)*t^(shape N-1):ℝ):ℂ)*halfPowerCarrier N z at J
  dsimp only
  unfold rotatedIntegrand realExteriorRayAmplitude
  rw [barnesSaddleBoundary_eq K one_pos wr,barnesSaddleIntegral_eq_gaussianNormalized K one_pos wr]
  change z^(N+1)*((t:ℂ)^N*E*(R*(D/((C:ℂ)*w)^(1/2:ℂ)*S))) =
    (exteriorRadialConstant K:ℂ)*halfPowerCarrier N z*((t^(shape N-1):ℝ):ℂ)*E*(R*S)
  calc
    _ = (z^(N+1)*(t:ℂ)^N/((C:ℂ)*w)^(1/2:ℂ))*(D*E*R*S) := by ring
    _ = _ := by rw [J]; unfold exteriorRadialConstant D C; simp only [ofReal_mul]; ring

theorem exterior_real_radial_pair {A B b ρ : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hρ : 0 < ρ) {N : ℕ} (hN : 2 ≤ N) {z : ℂ} (hn : ‖z‖ = 1) (hz : 0 < z.re)
    (hF : 0 < (realExteriorRate B A b).re) (hS : 0 < (realExteriorRate A B b).re)
    (f : realExteriorRate B A b*z = (ρ:ℂ)) (s : 0 < (realExteriorRate A B b*z).re) (ε : ℂ) :
    let G (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*exteriorPairAmplitude A B b z t ε
    IntegrableOn G (Ioi 0) ∧
      realExteriorMoment B A b N+ε*realExteriorMoment A B b N =
        (exteriorRadialConstant ((A+B)*b):ℂ)*halfPowerCarrier N z*(∫ t in Ioi (0:ℝ), G t) := by
  let V := realExteriorRate B A b
  let W := realExteriorRate A B b
  let K := (A+B)*b
  let C := (exteriorRadialConstant K:ℂ)*halfPowerCarrier N z
  let F := rotatedIntegrand (realExteriorRayAmplitude B A b) N V z
  let S := rotatedIntegrand (realExteriorRayAmplitude A B b) N W z
  let G (t : ℝ) := (gammaRadialWeight (shape N) ρ t:ℂ)*exteriorPairAmplitude A B b z t ε
  have v : 0 < (V*z).re := by change 0 < (realExteriorRate B A b*z).re; rw [f,ofReal_re]; exact hρ
  have K' : (B+A)*b = K := by unfold K; rw [add_comm B A]
  have iF : IntegrableOn (fun t => z^(N+1)*F t) (Ioi 0) :=
    (realExteriorRay_integrable hB hA hb hN hz v).const_mul _
  have iS : IntegrableOn (fun t => ε*(z^(N+1)*S t)) (Ioi 0) :=
    ((realExteriorRay_integrable hA hB hb hN hz s).const_mul _).const_mul _
  have H : EqOn (fun t => z^(N+1)*F t+ε*(z^(N+1)*S t)) (fun t => C*G t) (Ioi (0:ℝ)) := by
    intro t (ht : 0 < t)
    change z^(N+1)*F t+ε*(z^(N+1)*S t) = C*G t
    have B₀ := exterior_radial_density (A := B) (B := A) (b := b) (N := N) hn hz ht
    have A₀ := exterior_radial_density (A := A) (B := B) (b := b) (N := N) hn hz ht
    dsimp only at B₀ A₀
    have p : Complex.exp (-(V*z)*(t:ℂ)) = (Real.exp (-(ρ*t)):ℂ) := by
      rw [show V*z = (ρ:ℂ) from f,← ofReal_neg,← ofReal_mul,← ofReal_exp,neg_mul]
    have q : Complex.exp (-(W*z)*(t:ℂ)) =
        (Real.exp (-(ρ*t)):ℂ)*Complex.exp (-((W-V)*(z*(t:ℂ)))) := by
      have e : -(W*z)*(t:ℂ) = ((-(ρ*t):ℝ):ℂ)+ -((W-V)*(z*(t:ℂ))) := by
        rw [ofReal_neg,ofReal_mul,← show V*z = (ρ:ℂ) from f]
        ring
      rw [e,Complex.exp_add,← ofReal_exp]
    rw [show z^(N+1)*F t = _ from B₀,show z^(N+1)*S t = _ from A₀,K',p,q]
    unfold G exteriorPairAmplitude gammaRadialWeight C
    simp only [ofReal_mul,neg_mul,K,W,V]
    ring
  have i : IntegrableOn (fun t => z^(N+1)*F t+ε*(z^(N+1)*S t)) (Ioi 0) := iF.add iS
  have iCG := i.congr_fun H measurableSet_Ioi
  have Cn : C ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (exteriorRadialConstant_pos K).ne') (Complex.exp_ne_zero _)
  constructor
  · exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Cn) G).mp iCG
  · rw [realExteriorMoment_eq_rotatedRay hB hA hb hN hF hz v,
      realExteriorMoment_eq_rotatedRay hA hB hb hN hS hz s]
    change z^(N+1)*(∫ t in Ioi (0:ℝ), F t)+ε*(z^(N+1)*(∫ t in Ioi (0:ℝ), S t)) = C*_
    simp only [← integral_const_mul]
    rw [← integral_add iF iS]
    exact setIntegral_congr_fun measurableSet_Ioi H

end GLZ.ExteriorGamma
