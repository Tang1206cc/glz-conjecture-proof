module

public import GLZ.BetaLeftProjection
public import GLZ.BetaModePair
public import GLZ.WaveCarrier

/-! The leading half-order Laplace factor contributes exactly one half
of the ray argument. The remaining radial weight is real and positive. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.Binet GLZ.NegativeClock

noncomputable def leftBetaRadialConstant (a r : ℝ) : ℝ :=
  betaDensityLeading (betaParameter a r)*Real.sqrt Real.pi*(a+1)^(-1/2:ℝ)

theorem leftBetaRadialConstant_pos {a r : ℝ} (ha : 1 < a) : 0 < leftBetaRadialConstant a r := by
  unfold leftBetaRadialConstant
  exact mul_pos (mul_pos (betaDensityLeading_pos _) (Real.sqrt_pos.mpr Real.pi_pos))
    (Real.rpow_pos_of_pos (by linarith only [ha]) _)

noncomputable def leftBetaCarrier (N : ℕ) (H : ℝ) : ℂ :=
  Complex.exp (I*((shape N*Real.arctan (Real.pi/H):ℝ):ℂ))

theorem arg_leftBetaRay {H t : ℝ} (hH : 0 < H) (ht : 0 < t) :
    (leftBetaRay H t).arg = Real.arctan (Real.pi/H) := by
  let s := leftBetaRay H t
  have sp : 0 < s.re := by
    rw [(leftBetaRay_parts H t).1]
    exact div_pos (mul_pos hH ht) (betaClockNorm_pos H)
  have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl sp))
  rw [← Real.arctan_tan h.1 h.2,Complex.tan_arg,(leftBetaRay_parts H t).1,
    (leftBetaRay_parts H t).2]
  congr 1
  field_simp [hH.ne',ht.ne',(betaClockNorm_pos H).ne']

theorem commonBetaFactor_normalized {a r : ℝ} {s : ℂ} (hs : 0 < (((a:ℂ)+1)*s).re) :
    let u := ((a:ℂ)+1)*s
    commonBetaFactor a r s =
      ((betaDensityLeading (betaParameter a r):ℂ)*betaLaplacePrincipal u)*
        normalizedBetaAmplitude (betaParameter a r) u := by
  let u := ((a:ℂ)+1)*s
  let g := betaParameter a r
  let A := (betaDensityLeading g:ℂ)*betaLaplacePrincipal u
  have ne : u ≠ 0 := fun h => hs.ne' (by rw [show ((a:ℂ)+1)*s = u from rfl,h,zero_re])
  have a₀ : A ≠ 0 := by
    apply mul_ne_zero (ofReal_ne_zero.mpr (betaDensityLeading_pos g).ne')
    intro h
    have n := norm_betaLaplace_parameter_mul ne
    rw [h,mul_zero,norm_zero] at n
    exact (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (norm_pos_iff.mpr ne))).ne' n.symm
  change Complex.exp (moment 0 u-moment 0 (2*u))*centeredBeta g u =
    A*((centeredBeta g u/A)*scaleStirling 1 2 u)
  have E := scaleStirling_eq_exp_moments (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2)
    (show 0 < u.re from hs)
  simp only [ofReal_one,one_mul,ofReal_ofNat] at E
  rw [E]
  field_simp [a₀] <;> ring

theorem leftBeta_radial_carrier_eq {a H t : ℝ} (ha : 1 < a) (hH : 0 < H) (ht : 0 < t)
    (N : ℕ) (r : ℝ) :
    let s := leftBetaRay H t
    (leftBetaRay H 1)^(N+1)*(t:ℂ)^N*commonBetaFactor a r s =
      (leftBetaRadialConstant a r:ℂ)*leftBetaCarrier N H*
        ((t^((shape N)-1):ℝ):ℂ)*
        normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s) := by
  let S := leftBetaRay H 1
  let s := leftBetaRay H t
  let u := ((a:ℂ)+1)*s
  let g := betaParameter a r
  let θ := Real.arctan (Real.pi/H)
  have ap : 0 < a+1 := by linarith only [ha]
  have C : u = (((a+1)*t:ℝ):ℂ)*S := by
    change ((a:ℂ)+1)*leftBetaRay H t = _
    rw [← leftBetaRay_mul_real H t]
    push_cast
    ring
  have sp : 0 < s.re := by
    rw [(leftBetaRay_parts H t).1]
    exact div_pos (mul_pos hH ht) (betaClockNorm_pos H)
  have up : 0 < u.re := by
    simpa only [u,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ap sp
  have Sn : ‖S‖ = 1 := norm_leftBetaRay (by norm_num)
  have S₀ : S ≠ 0 := by rw [← norm_pos_iff,Sn]; norm_num
  have un : ‖u‖ = (a+1)*t := by
    rw [C,norm_mul,norm_real,Real.norm_of_nonneg (mul_nonneg ap.le ht.le),Sn,mul_one]
  have ua : u.arg = θ := by
    rw [← Complex.log_im,C,Complex.log_ofReal_mul (mul_pos ap ht) S₀,add_im,
      ofReal_im,zero_add,Complex.log_im]
    exact arg_leftBetaRay hH (by norm_num)
  have beta : betaLaplacePrincipal u =
      (((a+1)^(-1/2:ℝ)*t^(-1/2:ℝ)*Real.sqrt Real.pi:ℝ):ℂ)*
        Complex.exp (I*((-(1/2)*θ:ℝ):ℂ)) := by
    unfold betaLaplacePrincipal
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,inverse_cpow_polar up,un,ua,
      Real.mul_rpow ap.le ht.le,Complex.Gamma_ofReal,Real.Gamma_one_half_eq]
    push_cast
    ring
  have Sphase : S = Complex.exp ((θ:ℂ)*I) := by
    have h := norm_mul_exp_arg_mul_I S
    rw [Sn,ofReal_one,one_mul,arg_leftBetaRay hH (by norm_num : (0:ℝ) < 1)] at h
    exact h.symm
  have powPhase : S^(N+1) = Complex.exp (I*((((N:ℝ)+1)*θ:ℝ):ℂ)) := by
    rw [Sphase,← Complex.exp_nat_mul]
    push_cast
    ring
  have powT : (t:ℂ)^N*((t^(-1/2:ℝ):ℝ):ℂ) = ((t^(shape N-1):ℝ):ℂ) := by
    rw [← ofReal_pow,← ofReal_mul,← Real.rpow_natCast,← Real.rpow_add ht]
    congr 2
    unfold shape
    ring
  have ph : Complex.exp (I*((((N:ℝ)+1)*θ:ℝ):ℂ))*
      Complex.exp (I*((-(1/2)*θ:ℝ):ℂ)) = leftBetaCarrier N H := by
    rw [← Complex.exp_add,leftBetaCarrier]
    congr 1
    unfold θ shape
    push_cast
    ring
  change S^(N+1)*(t:ℂ)^N*commonBetaFactor a r s =
    (leftBetaRadialConstant a r:ℂ)*leftBetaCarrier N H*((t^(shape N-1):ℝ):ℂ)*
      normalizedBetaAmplitude g u
  rw [commonBetaFactor_normalized up,beta,powPhase,← ph,← powT]
  simp only [leftBetaRadialConstant,g,ofReal_mul]
  ring

theorem leftBetaCarrier_at_integer {H : ℝ} {N j : ℕ}
    (h : shape N*Real.arctan (Real.pi/H) = (j:ℝ)*Real.pi) :
    leftBetaCarrier N H = (-1:ℂ)^j := by
  rw [leftBetaCarrier,h,← Complex.exp_pi_mul_I,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

end GLZ.WaveNodes
