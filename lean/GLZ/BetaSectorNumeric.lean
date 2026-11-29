module

public import GLZ.GammaRadialTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Numerical bounds for the integrated fourth-order Beta remainder.
All constants are rational comparisons with analytic envelopes. -/

@[expose] public section

namespace GLZ.WaveNodes

open GLZ.GammaExpectation

theorem betaSector_error_mass_le {R d : ℝ} (hR : 120 ≤ R) (hd : (46/100)*R ≤ d) :
    (Real.sqrt R/Real.sqrt Real.pi)*
        ((1/2)*gammaRadialMass (3/2) d+300*gammaRadialMass (5/2) d+510*Real.exp (-d/5)/d)
      ≤ 3/20 := by
  let x := Real.sqrt R
  let y := Real.sqrt d
  let p := Real.sqrt Real.pi
  have R₀ : 0 < R := by linarith only [hR]
  have d₀ : 55 ≤ d := by linarith only [hR,hd]
  have hd₀ : 0 < d := by linarith only [d₀]
  have x₀ : 0 ≤ x := Real.sqrt_nonneg _
  have y₀ : 0 < y := Real.sqrt_pos.mpr hd₀
  have p₀ : 0 < p := Real.sqrt_pos.mpr Real.pi_pos
  have p₁ : 1 ≤ p := by
    unfold p
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((by norm_num : (1:ℝ) ≤ 3).trans Real.pi_gt_three.le)
  have x₂ : x^2 = R := Real.sq_sqrt R₀.le
  have wx : 10 ≤ x := by
    unfold x
    calc
      _ = Real.sqrt ((10:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hR])
  have D : (2/3:ℝ)*x ≤ y := by
    have L : ((2/3:ℝ)*x)^2 ≤ d := by
      rw [mul_pow,x₂]
      nlinarith only [hd,R₀]
    exact (sq_le_sq₀ (by positivity) y₀.le).mp (L.trans_eq (Real.sq_sqrt hd₀.le).symm)
  have H : x ≤ (3/2:ℝ)*y := by linarith only [D]
  have G₁ : Real.Gamma (3/2) = p/2 := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    unfold p
    ring
  have G₂ : Real.Gamma (5/2) = 3*p/4 := by
    rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),G₁]
    ring
  have d₁ : d^(3/2:ℝ) = d*y := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hd₀,Real.rpow_one,← Real.sqrt_eq_rpow]
  have d₂ : d^(5/2:ℝ) = d^2*y := by
    rw [show (5/2:ℝ) = 2+1/2 by norm_num,Real.rpow_add hd₀,Real.rpow_two,← Real.sqrt_eq_rpow]
  have A : x/(4*d*y) ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply H.trans
    have g := mul_le_mul_of_nonneg_right (show (3/2:ℝ) ≤ (1/100)*(4*d) by linarith only [d₀]) y₀.le
    exact g.trans_eq (by ring)
  have B : 225*x/(d^2*y) ≤ 12/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have d₂₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 55) d₀ 2
    calc
      _ ≤ (225*(3/2))*y := (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_right (show (225:ℝ)*(3/2) ≤ (12/100)*d^2 by
        linarith only [d₂₀]) y₀.le).trans_eq (by ring)
  have E : Real.exp (-d/5) ≤ 1/20000 := by
    have r : (11:ℝ) ≤ d/5 := by linarith only [d₀]
    have exp11 : 20000 ≤ Real.exp 11 := by
      have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
        ((by norm_num : (5/2:ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le) 11
      rw [← Real.exp_nat_mul,mul_one] at p
      exact (by norm_num : (20000:ℝ) ≤ (5/2)^11).trans p
    rw [show -d/5 = -(d/5) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (exp11.trans (Real.exp_le_exp.mpr r))
  have hₓ : (46/10)*x ≤ d := by
    have a := mul_le_mul_of_nonneg_right wx x₀
    rw [← pow_two] at a
    nlinarith only [a,hd,x₂]
  have W : 510*x/(p*d) ≤ 120 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have a := mul_le_mul_of_nonneg_right p₁ hd₀.le
    linarith only [hₓ,show 510*x ≤ 120*d by linarith only [hₓ,x₀],
      show (120:ℝ)*d ≤ 120*(p*d) by nlinarith only [a]]
  have C : (510*x/(p*d))*Real.exp (-d/5) ≤ 1/100 := by
    exact (mul_le_mul W E (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  change (x/p)*((1/2)*gammaRadialMass (3/2) d+300*gammaRadialMass (5/2) d+510*Real.exp (-d/5)/d) ≤ _
  unfold gammaRadialMass
  rw [G₁,G₂,d₁,d₂]
  have S : x/p*(1/2*(p/2/(d*y))+300*(3*p/4/(d^2*y))+510*Real.exp (-d/5)/d) =
      x/(4*d*y)+225*x/(d^2*y)+(510*x/(p*d))*Real.exp (-d/5) := by
    field_simp [p₀.ne',hd₀.ne',y₀.ne'] <;> ring
  rw [S]
  linarith only [A,B,C]

end GLZ.WaveNodes
