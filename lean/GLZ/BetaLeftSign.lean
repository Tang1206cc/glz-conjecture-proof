module

public import GLZ.BetaLeftIntegral
public import GLZ.BetaLowModes
public import GLZ.GammaRadialTail
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The upper-ray projection stays positive after averaging over both
parts of the radial Gamma integral. The total variation bound is the
numerical input to this left-window sign theorem. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation

theorem leftBeta_probe_sign_of_variation {N j : ℕ} (hN : 400 ≤ N)
    {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (hc : clock a r < 0)
    (hH : -clock a r ≤ Real.log (16*(N:ℝ)))
    (hphase : shape N*Real.arctan (Real.pi/(-clock a r)) = (j:ℝ)*Real.pi)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-r) := by
  let H := -clock a r
  let m := shape N
  let ρ := betaClockNorm H
  let ε := (-1:ℝ)^N
  let A := if ε = -1 ∧ a ≤ 2 then a-1 else 1
  let T := m/(2*ρ)
  let F (t : ℝ) := ∑' k, leftBetaDensity N a r H k t
  let w := gammaRadialWeight m ρ
  let M := gammaRadialMass m ρ
  let p := (7/8:ℝ)^m
  let J := Ioc (0:ℝ) T
  let K := Ioi T
  let D := 10000*m^3*A
  have N₀ : (400:ℝ) ≤ N := by exact_mod_cast hN
  have m₂ : 2 < m := by unfold m shape; linarith only [N₀]
  have mp : 0 < m := by linarith only [m₂]
  have ρp : 0 < ρ := betaClockNorm_pos H
  have Tp : 0 < T := div_pos mp (by positivity)
  have Mp : 0 < M := gammaRadialMass_pos mp ρp
  have mp' : 0 < m-2 := sub_pos.mpr m₂
  have D₀ : 0 ≤ D := by
    have a₀ : 0 ≤ A := by unfold A; split_ifs <;> linarith only [ha]
    unfold D
    positivity
  have Ap : 0 < A := by unfold A; split_ifs <;> linarith only [ha]
  have ε₀ : ε = 1 ∨ ε = -1 := by
    have p (n : ℕ) : (-1:ℝ)^n = 1 ∨ (-1:ℝ)^n = -1 := by
      induction n with
      | zero => simp
      | succ n IH =>
        rw [pow_succ]
        rcases IH with h | h <;> rw [h] <;> norm_num
    exact p N
  have p₁ : p ≤ 1/100 := (half_gamma_shape_numbers hN).1
  have p₂ : 50000*m^3*p ≤ 1/100 := (half_gamma_shape_numbers hN).2
  have ρU : ρ^2 ≤ (m-1)*(m-2) := by
    have b := betaClockNorm_small N₀ ⟨(neg_pos.mpr hc).le,hH⟩
    have low : (N:ℝ)/4 ≤ m-2 := by unfold m shape; linarith only [N₀]
    have h : 1 ≤ m-1 := by linarith only [m₂]
    exact b.trans (low.trans (le_mul_of_one_le_left mp'.le h))
  obtain ⟨iF,eF⟩ : IntegrableOn F (Ioi 0) ∧ _ :=
    pencil_leftBeta_integral (by omega : 0 < N) ha hr hc
  have w₀ (t : ℝ) (ht : 0 < t) : 0 ≤ w t := by unfold w gammaRadialWeight; positivity
  have iw : IntegrableOn w (Ioi 0) := gammaRadialWeight_integrable mp ρp
  have rF (t : ℝ) : (F t).re = w t*(∑' k, leftBetaWeightedMode a r H t ε k).re := by
    unfold F w leftBetaDensity gammaRadialWeight ε m ρ
    simp only [tsum_mul_left,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have iR : IntegrableOn (fun t => (F t).re) (Ioi 0) := iF.re
  have jSub : J ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have kSub : K ⊆ Ioi 0 := Ioi_subset_Ioi Tp.le
  have high : (19/100)*A*(∫ t in K, w t) ≤ (∫ t in K, (F t).re) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((iw.mono_set kSub).const_mul _) (iR.mono_set kSub) measurableSet_Ioi
    intro t ht
    have q := (leftBetaHighMode_projection N₀ ha hr hc hH ht.le ε₀ V V₀).2
    rw [rF]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left q (w₀ t (Tp.trans ht)))
  have WJ : (∫ t in J, w t) ≤ M*p := by
    have x := gammaRadial_half_bound mp mp ρp
    simpa only [sub_self,Real.rpow_zero,mul_one] using x
  have mass : (99/100)*M ≤ ∫ t in K, w t := by
    have e : (∫ t in J, w t)+(∫ t in K, w t) = M := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (iw.mono_set jSub) (iw.mono_set kSub),Ioc_union_Ioi_eq_Ioi Tp.le]
      exact integral_gammaRadialWeight mp ρp
    linarith only [e,WJ,mul_le_mul_of_nonneg_left p₁ Mp.le]
  let v (t : ℝ) := w t*(1+t^(-2:ℝ))
  have iV : IntegrableOn v J := by
    have ix : IntegrableOn (gammaRadialWeight (m-2) ρ) J :=
      (gammaRadialWeight_integrable mp' ρp).mono_set jSub
    apply ((iw.mono_set jSub).add ix).congr
    filter_upwards [ae_restrict_mem (s := J) (μ := volume) measurableSet_Ioc] with t ht
    change w t+gammaRadialWeight (m-2) ρ t = v t
    unfold v
    rw [mul_add,mul_one,gammaRadial_inverse_two_kernel ht.1]
  have low : -(D*(∫ t in J, v t)) ≤ ∫ t in J, (F t).re := by
    rw [← neg_mul,← integral_const_mul]
    apply setIntegral_mono_on (iV.const_mul (-D)) (iR.mono_set jSub) measurableSet_Ioc
    intro t ht
    have b := (norm_leftBetaLowMode_sum hN ha hr hc hH ht.1 ht.2 ε₀ V V₀).2
    have q := (abs_le.mp ((abs_re_le_norm _).trans b)).1
    rw [rF]
    exact (by
      calc
        _ = w t*(-(D*(1+t^(-2:ℝ)))) := by unfold v; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left q (w₀ t ht.1))
  have lowU : D*(∫ t in J, v t) ≤ (1/100)*A*M := by
    have q := gammaRadial_half_weighted_bound m₂ ρp ρU
    calc
      _ ≤ D*(5*M*p) := mul_le_mul_of_nonneg_left q D₀
      _ = (A*M)*(50000*m^3*p) := by unfold D; ring
      _ ≤ (A*M)*(1/100) := mul_le_mul_of_nonneg_left p₂ (mul_nonneg Ap.le Mp.le)
      _ = _ := by ring
  have highL : ((19/100)*A)*((99/100)*M) ≤ ∫ t in K, (F t).re :=
    (mul_le_mul_of_nonneg_left mass (by positivity)).trans high
  have S : 0 < (∫ t in Ioi (0:ℝ), F t).re := by
    change 0 < RCLike.re (∫ t in Ioi (0:ℝ), F t)
    rw [← integral_re iF]
    change 0 < ∫ t in Ioi (0:ℝ), (F t).re
    rw [← Ioc_union_Ioi_eq_Ioi Tp.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (iR.mono_set jSub) (iR.mono_set kSub)]
    have P := mul_pos Ap Mp
    linarith only [low,lowU,highL,P]
  have e := leftBetaCarrier_at_integer hphase
  have c : (-1:ℂ)^j = (((-1:ℝ)^j:ℝ):ℂ) := by push_cast <;> rfl
  rw [e,c,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at eF
  let U := (1+r)^(2*N+1)*(2*(centeredSpeed N a (a/(a-1))*leftBetaRadialConstant a r))
  let W := (∫ t in Ioi (0:ℝ), F t).re
  let x := (pencil N (a/(a-1)^2)).eval (-r)
  have Up : 0 < U := by
    have C : 0 < centeredSpeed N a (a/(a-1)) := by
      unfold centeredSpeed
      exact mul_pos (pow_pos (div_pos (zero_lt_one.trans ha) (sub_pos.mpr ha)) _) (Real.exp_pos _)
    exact mul_pos (pow_pos (by linarith only [hr]) _)
      (mul_pos (by norm_num) (mul_pos C (leftBetaRadialConstant_pos ha)))
  have parity : (-1:ℝ)^j*(-1:ℝ)^j = 1 := by
    rw [← pow_two,← pow_mul,mul_comm j 2,pow_mul]
    norm_num
  have eq : r*((-1:ℝ)^(j+1)*x) = U*W := by
    change U*((-1:ℝ)^j*W) = -r*x at eF
    rw [pow_succ]
    linear_combination -((-1:ℝ)^j)*eF + (U*W)*parity
  have P : 0 < r*((-1:ℝ)^(j+1)*x) := by rw [eq]; exact mul_pos Up S
  exact pos_of_mul_pos_right P hr.le

end GLZ.WaveNodes
