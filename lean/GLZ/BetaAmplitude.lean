module

public import GLZ.BetaClock
public import GLZ.WaveBeta
public import GLZ.WaveNormalized

/-! Exact Beta normalization. Duplication and Binet's formula leave a
common Beta integral and four bounded logarithmic Gamma terms. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.Binet GLZ.NegativeClock

noncomputable def betaTransform (g : ℝ) (u : ℂ) : ℂ :=
  ∫ t in Ioo (0:ℝ) 1, Complex.cosh ((g:ℂ)*u*(Real.sqrt t:ℂ))*betaDensity (u+1/2) t

noncomputable def betaGammaLog (b : ℝ) (s : ℂ) : ℂ :=
  let u := ((b:ℂ)+1)*s
  moment 0 ((b:ℂ)*s)-moment 0 s+moment 0 u-moment 0 (2*u)

noncomputable def betaConstantLog (b : ℝ) : ℝ :=
  Real.log b/2-2*Real.log (Real.sqrt Real.pi)-Real.log 2/2

theorem gamma_half_ratio {s : ℂ} (hs : 0 < s.re) :
    Gamma (1+s)/Gamma (s+1/2) =
      Complex.exp (Complex.log s/2+2*moment 0 s-moment 0 (2*s)) := by
  let C := (Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ)
  have sn : s ≠ 0 := fun e => hs.ne' (by rw [e,zero_re])
  have s₂ : 0 < ((2:ℂ)*s).re := by
    rw [mul_re]
    norm_num
    positivity
  have gp : 0 < (1+s).re := by rw [add_re,one_re]; positivity
  have gh : 0 < (s+1/2).re := by
    rw [add_re,show (1/2:ℂ).re = 1/2 by norm_num]
    positivity
  have logtwo : Complex.log (2:ℂ) = Complex.ofReal (Real.log 2) := by
    simpa only [ofReal_ofNat] using (Complex.ofReal_log (by norm_num : 0 ≤ (2:ℝ))).symm
  have du := Gamma_mul_Gamma_add_half (s+1/2)
  rw [show s+1/2+1/2 = 1+s by ring,show 2*(s+1/2) = 1+2*s by ring,
      show (1:ℂ)-(1+2*s) = -2*s by ring,
      cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0),
      logtwo] at du
  have h : Gamma (1+s)/Gamma (s+1/2) =
      Gamma (1+s)^2/(Gamma (1+2*s)*Complex.exp ((Real.log 2:ℂ)*(-2*s))*(Real.sqrt Real.pi:ℂ)) := by
    rw [← du]
    field_simp [Gamma_ne_zero_of_re_pos gp,Gamma_ne_zero_of_re_pos gh]
  let A := (s+1/2)*Complex.log s-s+(C:ℂ)+moment 0 s
  let B := (2*s+1/2)*Complex.log (2*s)-2*s+(C:ℂ)+moment 0 (2*s)
  have e₁ : Gamma (1+s) = Complex.exp A := by rw [add_comm]; exact gamma_add_one_binet hs
  have e₂ : Gamma (1+2*s) = Complex.exp B := by rw [add_comm]; exact gamma_add_one_binet s₂
  have P : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have E : (Real.sqrt Real.pi:ℂ) = Complex.exp ((Real.log (Real.sqrt Real.pi):ℝ):ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log P]
  rw [h,e₁,e₂,E,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_add,← Complex.exp_sub]
  congr 1
  dsimp only [A,B,C]
  rw [show (2:ℂ)*s = ((2:ℝ):ℂ)*s by norm_num,
    Complex.log_ofReal_mul (by norm_num : 0 < (2:ℝ)) sn]
  push_cast
  ring

private theorem transform_eq {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) {s : ℂ} (hs : 0 < s.re) :
    let u := ((b:ℂ)+1)*s
    betaTransform (betaParameter b r) u = (Real.sqrt Real.pi:ℂ)*Gamma (u+1/2)*
      regularizedHGFun 0 ({1+((b:ℂ)+1)*s} : Multiset ℂ) ((b*r:ℝ)*s^2) := by
  let u := ((b:ℂ)+1)*s
  have bn : ((b:ℂ)+1) ≠ 0 := by
    have bp : 0 < ((b:ℂ)+1).re := by simp only [add_re,ofReal_re,one_re]; positivity
    exact fun e => bp.ne' (by rw [e,zero_re])
  have eq : ((betaParameter b r:ℝ):ℂ)*u = ((2*Real.sqrt (b*r):ℝ):ℂ)*s := by
    dsimp [betaParameter,u]
    push_cast
    rw [add_comm (1:ℂ)]
    field_simp [bn]
  dsimp only
  change (∫ t in Ioo (0:ℝ) 1, Complex.cosh ((betaParameter b r:ℂ)*u*(Real.sqrt t:ℂ))*
    betaDensity (u+1/2) t) = _
  simp_rw [eq]
  exact regularized_wave_beta hb hr s hs

/-- Exact uncentered Beta integral for the interpolated single residue. -/
theorem interpolatedAmplitude_beta {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    interpolatedAmplitude b r s =
      Complex.exp ((Real.log (normalizer b*r):ℂ)*s+(betaConstantLog b:ℂ)+betaGammaLog b s)*
        betaTransform (betaParameter b r) (((b:ℂ)+1)*s) := by
  let u := ((b:ℂ)+1)*s
  let T := betaTransform (betaParameter b r) u
  let S := Real.sqrt Real.pi
  have sn : s ≠ 0 := fun e => hs.ne' (by rw [e,zero_re])
  have sp : 0 < S := Real.sqrt_pos_of_pos Real.pi_pos
  have ub : 0 < u.re := by
    simpa only [u,mul_re,add_re,add_im,ofReal_re,ofReal_im,one_re,one_im,add_zero,zero_mul,sub_zero]
      using mul_pos (show 0 < b+1 by positivity) hs
  have up : 0 < (u+1/2).re := by
    rw [add_re,show (1/2:ℂ).re = 1/2 by norm_num]
    positivity
  have eq : hyperFactor b r s = (Gamma (1+u)/Gamma (u+1/2))*T/(S:ℂ) := by
    dsimp only [T]
    rw [hyperFactor,transform_eq hb hr.le hs]
    change _ = Gamma (1+u)/Gamma (u+1/2)*((S:ℂ)*Gamma (u+1/2)*_)/(S:ℂ)
    let V := Gamma (1+u)
    let G := Gamma (u+1/2)
    let F := regularizedHGFun 0 ({1+((b:ℂ)+1)*s} : Multiset ℂ) ((b*r:ℝ)*s^2)
    have gn : G ≠ 0 := Gamma_ne_zero_of_re_pos up
    change V*F = (V/G)*((S:ℂ)*G*F)/(S:ℂ)
    symm
    calc
      _ = V*F*((G:ℂ)⁻¹*G)*((S:ℂ)*(S:ℂ)⁻¹) := by simp only [div_eq_mul_inv]; ring
      _ = _ := by rw [inv_mul_cancel₀ gn,mul_inv_cancel₀ (ofReal_ne_zero.mpr sp.ne'),mul_one,mul_one]
  have logS : ((S:ℂ)⁻¹) = Complex.exp ((-Real.log S:ℝ):ℂ) := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_exp,Real.exp_neg,Real.exp_log sp]
  let L := (Real.log (normalizer b*r):ℂ)*s-Complex.log s/2+(prefactorLog b:ℂ)+logAmplitude b s
  let G := Complex.log u/2+2*moment 0 u-moment 0 (2*u)
  rw [amplitude_eq_normalized hb hr hs,eq,gamma_half_ratio ub]
  change Complex.exp L*(Complex.exp G*T/(S:ℂ)) = _
  rw [div_eq_mul_inv,logS]
  calc
    _ = Complex.exp (L+G+((-Real.log S:ℝ):ℂ))*T := by
      rw [Complex.exp_add (L+G),Complex.exp_add L G]
      ring
    _ = _ := by
      congr 2
      have bp : 0 < b+1 := by positivity
      have logu : Complex.log u = (Real.log (b+1):ℂ)+Complex.log s := by
        dsimp only [u]
        rw [← ofReal_one,← ofReal_add,Complex.log_ofReal_mul bp sn]
      dsimp only [L,G]
      rw [logu]
      dsimp [prefactorLog,betaConstantLog,betaGammaLog,logAmplitude,S,u]
      push_cast
      ring

end GLZ.WaveNodes
