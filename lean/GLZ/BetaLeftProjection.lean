module

public import GLZ.BetaLeftRay
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform positivity of the principal mode on the upper ray in
the left time window. The odd-order speed gap is retained explicitly. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex MeasureTheory GLZ.NegativeClock

private theorem beta_exp_amplitude_close {μ L : ℂ}
    (hμ : ‖μ-1‖ ≤ 38/100) (hL : ‖L‖ ≤ 17/1000) :
    ‖μ*Complex.exp L-1‖ ≤ 427/1000 := by
  have e := (Complex.norm_exp_sub_one_le (hL.trans (by norm_num))).trans
    (by linarith only [hL] : 2*‖L‖ ≤ 34/1000)
  have w := norm_add_le (Complex.exp L-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at w
  have W : ‖Complex.exp L‖ ≤ 1034/1000 := by linarith only [w,e]
  rw [show μ*Complex.exp L-1 = (μ-1)*Complex.exp L+(Complex.exp L-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul hμ W (norm_nonneg _) (by norm_num)) e).trans (by norm_num)

private theorem well_damped_projection {μ L z : ℂ} {ε : ℝ}
    (hμ : ‖μ-1‖ ≤ 38/100) (hL : ‖L‖ ≤ 17/1000) (hε : |ε| ≤ 1) (hz : 17 ≤ z.re) :
    (1/5:ℝ) ≤ (μ*Complex.exp L*(1+(ε:ℂ)*Complex.exp (-z))).re := by
  let V := μ*Complex.exp L
  have U := beta_exp_amplitude_close hμ hL
  have v : (573/1000:ℝ) ≤ V.re := by
    have q := (abs_le.mp ((abs_re_le_norm (V-1)).trans U)).1
    rw [sub_re,one_re] at q
    linarith only [q]
  have Vn : ‖V‖ ≤ 1427/1000 := by
    have t := norm_add_le (V-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at t
    change ‖V-1‖ ≤ 427/1000 at U
    linarith only [t,U]
  have Z : ‖Complex.exp (-z)‖ ≤ 1/10 := by
    rw [Complex.norm_exp,neg_re,Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
    linarith only [Real.add_one_le_exp z.re,hz]
  have M : ‖V*((ε:ℂ)*Complex.exp (-z))‖ ≤ (1427/1000)*1*(1/10) := by
    rw [← mul_assoc,norm_mul,norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul Vn hε (abs_nonneg _) (by norm_num)) Z (norm_nonneg _) (by norm_num)
  have R := (abs_le.mp ((abs_re_le_norm _).trans M)).1
  change (1/5:ℝ) ≤ (V*(1+(ε:ℂ)*Complex.exp (-z))).re
  rw [mul_add,mul_one,add_re]
  linarith only [v,R]

noncomputable def leftBetaMode (a r H t ε : ℝ) (k : ℕ) : ℂ :=
  let s := leftBetaRay H t
  let D := clock a r-a*clock a⁻¹ r
  let L := betaBranchLog a s
  normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s)*
    Complex.exp L*(1+(ε:ℂ)*Complex.exp (-(leftBetaFrequency a D k s+2*L)))

noncomputable def leftBetaModeScale (a r H t ε : ℝ) : ℝ :=
  let D := clock a r-a*clock a⁻¹ r
  let z := leftBetaFrequency a D 0 (leftBetaRay H t)
  if ε = -1 ∧ a ≤ 2 then min 1 z.re else 1

theorem leftBetaPrincipal_projection {N a r t ε : ℝ} (hN : 400 ≤ N) (ha : 1 < a)
    (hr : 0 < r) (hc : clock a r < 0) (hH : -clock a r ≤ Real.log (16*N))
    (ht : (N+1/2)/(2*betaClockNorm (-clock a r)) ≤ t) (hε : ε = 1 ∨ ε = -1)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4) :
    let H := -clock a r
    (1/5:ℝ)*leftBetaModeScale a r H t ε ≤ (leftBetaMode a r H t ε 0).re := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  let s := leftBetaRay H t
  let L := betaBranchLog a s
  let Z := leftBetaFrequency a D 0 s
  let z := Z+2*L
  let g := betaParameter a r
  let β := leftBetaDamping a H t
  let u := ((a:ℂ)+1)*s
  let μ := normalizedBetaAmplitude g u
  have ap : 0 < a := by linarith
  have hp : 0 < H := neg_pos.mpr hc
  obtain ⟨t₂,ρ,_⟩ := betaClockNorm_large_ray hN ⟨hp.le,hH⟩ ht
  have tp : 0 < t := by linarith only [t₂]
  have sp : 0 < s.re := by
    rw [(leftBetaRay_parts H t).1]
    exact div_pos (mul_pos hp tp) (betaClockNorm_pos H)
  have sg : ‖s‖ = t := norm_leftBetaRay tp.le
  have up : 0 < u.re := by
    simpa only [u,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_pos (show 0 < a+1 by positivity) sp
  have ub : (40:ℝ) ≤ ‖u‖ := by
    unfold u
    rw [norm_mul,sg,← ofReal_one,← ofReal_add,norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ a+1)]
    nlinarith only [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ a+1 by linarith) tp.le,t₂]
  have hG : g ∈ Icc (0:ℝ) (71/100) := by
    have gp : 0 ≤ g := by unfold g betaParameter; positivity
    have s₂ : g^2 < 1/2 := betaParameter_sq_lt_half_of_clock_nonpos ha hr hc.le
    exact ⟨gp,(sq_le_sq₀ gp (by norm_num)).mp (s₂.le.trans (by norm_num))⟩
  have hμ : ‖μ-1‖ ≤ 38/100 := normalizedBetaAmplitude_close hG up ub V V₀
  have hL : ‖L‖ ≤ 17/1000 := betaBranchLog_norm_small ha.le sp (sg ▸ t₂)
  have β₀ : 0 ≤ β := by
    unfold β leftBetaDamping
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg _)) tp.le)
      (betaClockNorm_pos H).le
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
    ((radius_lt_half_of_clock_nonpos ha.le hr hc.le).trans (by norm_num))).le
  have Z₀ : 0 ≤ Z.re := β₀.trans (leftBetaFrequency_re_ge ha.le Dp hp.le tp.le 0)
  change (1/5:ℝ)*(if ε = -1 ∧ a ≤ 2 then min 1 Z.re else 1) ≤
    (μ*Complex.exp L*(1+(ε:ℂ)*Complex.exp (-z))).re
  by_cases hs : a ≤ 2
  · have W : (949/1000:ℝ)*Z.re ≤ z.re ∧ |z.im| ≤ (13/25:ℝ)*z.re :=
      leftBetaFrequency_corrected_wedge hN ha hs hr hc hH ht
    rcases hε with rfl | rfl
    · simp only [show (1:ℝ) ≠ -1 by norm_num,false_and,ite_false,mul_one,ofReal_one,one_mul]
      exact beta_principal_even_projection hμ hL
        ((mul_nonneg (by norm_num : (0:ℝ) ≤ 949/1000) Z₀).trans W.1) W.2
    · simpa only [true_and,hs,ite_true,ofReal_neg,ofReal_one,neg_mul,one_mul,← sub_eq_add_neg] using
        beta_principal_odd_projection Z₀ hμ hL W.1 W.2
  · have B : 18 ≤ β := by
      unfold β leftBetaDamping
      apply (le_div_iff₀ (betaClockNorm_pos H)).mpr
      have p : (9:ℝ) ≤ Real.pi^2 := by
        simpa only [show (3:ℝ)^2 = 9 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 2
      have ap : 1 ≤ a-1 := by push_neg at hs; linarith
      have h : (9:ℝ) ≤ (a-1)*Real.pi^2 :=
        p.trans (le_mul_of_one_le_left (sq_nonneg _) ap)
      nlinarith only [mul_le_mul_of_nonneg_right h tp.le,ρ]
    have b := leftBetaFrequency_re_ge ha.le Dp hp.le tp.le 0
    have E := (abs_le.mp (abs_re_le_norm L)).1
    have Zp : 17 ≤ z.re := by
      unfold z
      rw [add_re,mul_re,show (2:ℂ).re = (2:ℝ) by norm_num,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero]
      linarith only [B,b,hL,E]
    have e : |ε| ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
    simpa only [hs,and_false,ite_false,mul_one] using well_damped_projection hμ hL e Zp

end GLZ.WaveNodes
