module

public import GLZ.BetaLeftAmplitudeBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Away from the small radial tail the other odd frequencies have a
uniformly small sum, including the cancellation in the odd-order case. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock

noncomputable def leftBetaRayRate (H t : ℝ) : ℝ :=
  2*Real.pi^2*t/betaClockNorm H

noncomputable def leftBetaWeightedMode (a r H t ε : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (((2*(k:ℝ)*Real.pi:ℝ):ℂ)*I*leftBetaRay H t)*leftBetaMode a r H t ε k

theorem norm_leftBetaWeightedMode (a r H t ε : ℝ) (k : ℕ) :
    ‖leftBetaWeightedMode a r H t ε k‖ =
      Real.exp (-leftBetaRayRate H t*(k:ℝ))*‖leftBetaMode a r H t ε k‖ := by
  rw [leftBetaWeightedMode,norm_mul,Complex.norm_exp]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,zero_sub,
    mul_one,add_zero,(leftBetaRay_parts H t).2]
  congr 2
  unfold leftBetaRayRate
  ring

private theorem norm_exp_of_small {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z‖ ≤ 3 := by
  rw [Complex.norm_exp]
  exact ((Real.exp_le_exp.mpr ((re_le_norm z).trans hz)).trans Real.exp_one_lt_three.le)

theorem leftBetaModeScale_ge {N a r t ε : ℝ} (hN : 400 ≤ N) (ha : 1 < a) (hr : 0 < r)
    (hc : clock a r < 0) (hH : -clock a r ≤ Real.log (16*N))
    (ht : (N+1/2)/(2*betaClockNorm (-clock a r)) ≤ t) :
    (if ε = -1 ∧ a ≤ 2 then a-1 else 1) ≤ leftBetaModeScale a r (-clock a r) t ε := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  have Hp : 0 ≤ H := (neg_pos.mpr hc).le
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
      ((radius_lt_half_of_clock_nonpos ha.le hr hc.le).trans (by norm_num))).le
  obtain ⟨tt,R,_⟩ := betaClockNorm_large_ray hN ⟨Hp,hH⟩ ht
  have t₀ : 0 ≤ t := (by norm_num : (0:ℝ) ≤ 20).trans tt
  unfold leftBetaModeScale
  split_ifs with h
  · have p := leftBetaDamping_ge_speed ha.le R
    have q := leftBetaFrequency_re_ge ha.le Dp Hp t₀ 0
    exact le_min (by linarith only [h.2]) (by linarith only [p,q,ha])
  · exact le_rfl

theorem norm_leftBetaMode_high_le {N a r t ε : ℝ} (hN : 400 ≤ N) (ha : 1 < a)
    (hr : 0 < r) (hc : clock a r < 0) (hH : -clock a r ≤ Real.log (16*N))
    (ht : (N+1/2)/(2*betaClockNorm (-clock a r)) ≤ t) (hε : ε = 1 ∨ ε = -1)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4)
    (k : ℕ) :
    let H := -clock a r
    ‖leftBetaMode a r H t ε k‖ ≤ 60*(2*(k:ℝ)+1)*leftBetaModeScale a r H t ε := by
  let H := -clock a r
  let D := clock a r-a*clock a⁻¹ r
  let s := leftBetaRay H t
  let L := betaBranchLog a s
  let μ := normalizedBetaAmplitude (betaParameter a r) (((a:ℂ)+1)*s)
  let Z := leftBetaFrequency a D 0 s
  let Y := leftBetaFrequency a D k s
  let z := Y+2*L
  let K := 2*(k:ℝ)+1
  have K₁ : 1 ≤ K := by unfold K; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have Kp : 0 ≤ K := zero_le_one.trans K₁
  have hp : 0 < H := neg_pos.mpr hc
  obtain ⟨tt,R,_⟩ := betaClockNorm_large_ray hN ⟨hp.le,hH⟩ ht
  have tp : 0 < t := (by norm_num : (0:ℝ) < 20).trans_le tt
  have sp : 0 < s.re := leftBetaRay_re_pos hp tp
  have S : ‖s‖ = t := norm_leftBetaRay tp.le
  have Dp : 0 ≤ D := (clock_gap_pos ha hr
      ((radius_lt_half_of_clock_nonpos ha.le hr hc.le).trans (by norm_num))).le
  have v₀ : 18*(a-1) ≤ Z.re :=
    (leftBetaDamping_ge_speed ha.le R).trans (leftBetaFrequency_re_ge ha.le Dp hp.le tp.le 0)
  have Zp : 0 ≤ Z.re := (by linarith only [ha] : 0 ≤ 18*(a-1)).trans v₀
  have ZY : Z.re ≤ Y.re := leftBetaFrequency_re_mono ha.le tp.le k
  have L₀ : ‖L‖ ≤ 17/1000 := betaBranchLog_norm_small ha.le sp (S ▸ tt)
  have M : ‖μ‖ ≤ 3 := by
    have q := norm_leftBetaAmplitude_le ha hr hc tp V V₀
    have s₀ : 4 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) tp.le).mpr
      ((by norm_num : (4:ℝ)^2 ≤ 20).trans tt)
    have h := (div_le_one (Real.sqrt_pos.mpr tp)).mpr s₀
    linarith only [q,h]
  have E : ‖Complex.exp L‖ ≤ 3 := norm_exp_of_small (L₀.trans (by norm_num))
  have E' : ‖Complex.exp (-L)‖ ≤ 3 := norm_exp_of_small (by rw [norm_neg]; linarith only [L₀])
  have Q : ‖Complex.exp (-Y)‖ ≤ 1 := by
    rw [Complex.norm_exp,neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Zp.trans ZY)
  have P : ‖(ε:ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
  change ‖leftBetaMode a r H t ε k‖ ≤ 60*K*leftBetaModeScale a r H t ε
  by_cases C : ε = -1 ∧ a ≤ 2
  · obtain ⟨e,hA⟩ := C
    have W := leftBetaFrequency_corrected_wedge hN ha hA hr hc hH ht
    change (949/1000:ℝ)*Z.re ≤ (Z+2*L).re ∧ _ at W
    have zp : 0 ≤ z.re := by
      have w : 0 ≤ (Z+2*L).re :=
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 949/1000) Zp).trans W.1
      unfold z
      rw [add_re]
      rw [add_re] at w
      linarith only [w,ZY]
    have Q₀ := norm_one_sub_exp_neg_le zp
    have YU : ‖Y‖ ≤ K*(2*Z.re) :=
      (norm_leftBetaFrequency_le a D k s).trans
        (mul_le_mul_of_nonneg_left (norm_leftBetaPrincipalFrequency_le ha hA hr hc.le tp.le) Kp)
    have LS := betaBranchLog_norm_speed ha.le sp
    have U : ‖z‖ ≤ 3*K*Z.re := by
      unfold z
      apply (norm_add_le _ _).trans
      rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      have l : a-1 ≤ Z.re := by linarith only [v₀,ha]
      have g := le_mul_of_one_le_left Zp K₁
      linarith only [YU,LS,l,g]
    have h : ‖1-Complex.exp (-z)‖ ≤ 6*K*min 1 Z.re := by
      rcases le_total 1 Z.re with h | h
      · rw [min_eq_left h]
        linarith only [Q₀.trans (min_le_left _ _),K₁]
      · rw [min_eq_right h]
        have p := Q₀.trans (min_le_right _ _)
        linarith only [p,U]
    unfold leftBetaMode leftBetaModeScale
    change ‖μ*Complex.exp L*(1+(ε:ℂ)*Complex.exp (-z))‖ ≤
      60*K*(if ε = -1 ∧ a ≤ 2 then min 1 Z.re else 1)
    rw [if_pos ⟨e,hA⟩,e,ofReal_neg,ofReal_one,neg_mul,one_mul,← sub_eq_add_neg,norm_mul,norm_mul]
    have m : ‖μ‖*‖Complex.exp L‖ ≤ 9 :=
      (mul_le_mul M E (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by norm_num)
    have mm := mul_le_mul m h (norm_nonneg _) (by norm_num)
    have p := mul_nonneg Kp (le_min zero_le_one Zp)
    linarith only [mm,p]
  · have F : leftBetaMode a r H t ε k =
        μ*(Complex.exp L+(ε:ℂ)*Complex.exp (-L)*Complex.exp (-Y)) := by
      unfold leftBetaMode
      change μ*Complex.exp L*(1+(ε:ℂ)*Complex.exp (-z)) = _
      have es : Complex.exp L*Complex.exp (-z) = Complex.exp (-L)*Complex.exp (-Y) := by
        rw [← Complex.exp_add,← Complex.exp_add]
        congr 1
        unfold z
        ring
      linear_combination μ*(ε:ℂ)*es
    rw [F,norm_mul]
    have U : ‖Complex.exp L+(ε:ℂ)*Complex.exp (-L)*Complex.exp (-Y)‖ ≤ 6 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,P,one_mul]
      exact (add_le_add E (mul_le_mul E' Q (norm_nonneg _) (by norm_num))).trans (by norm_num)
    change _ ≤ 60*K*(if ε = -1 ∧ a ≤ 2 then min 1 Z.re else 1)
    rw [if_neg C,mul_one]
    have v := mul_le_mul M U (norm_nonneg _) (by norm_num)
    linarith only [v,K₁]

private theorem oddFrequency_le_three_pow (k : ℕ) : 2*k+1 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k h =>
    rw [pow_succ]
    omega

private theorem exp_leftBetaRayRate_small {H t : ℝ} (h : betaClockNorm H ≤ t/2) :
    Real.exp (-leftBetaRayRate H t) ≤ 1/1000000 := by
  have p : (9:ℝ) ≤ Real.pi^2 := by
    simpa only [show (3:ℝ)^2 = 9 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) Real.pi_gt_three.le 2
  have R : (20:ℝ) ≤ leftBetaRayRate H t := by
    unfold leftBetaRayRate
    apply (le_div_iff₀ (betaClockNorm_pos H)).mpr
    have tp : 0 ≤ t := by linarith only [h,betaClockNorm_pos H]
    nlinarith only [h,mul_le_mul_of_nonneg_right p tp,tp]
  have P : (2:ℝ)^20 ≤ Real.exp 20 := by
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 20
    rw [← Real.exp_nat_mul] at v
    norm_num at v ⊢
    exact v
  apply (Real.exp_le_exp.mpr (neg_le_neg R)).trans
  rw [Real.exp_neg,← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  norm_num at P ⊢
  linarith only [P]

theorem leftBetaHighMode_projection {N a r t ε : ℝ} (hN : 400 ≤ N) (ha : 1 < a)
    (hr : 0 < r) (hc : clock a r < 0) (hH : -clock a r ≤ Real.log (16*N))
    (ht : (N+1/2)/(2*betaClockNorm (-clock a r)) ≤ t) (hε : ε = 1 ∨ ε = -1)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4) :
    let H := -clock a r
    let f := leftBetaWeightedMode a r H t ε
    Summable (fun k => ‖f k‖) ∧
      (19/100:ℝ)*(if ε = -1 ∧ a ≤ 2 then a-1 else 1) ≤ (∑' k, f k).re := by
  let H := -clock a r
  let f := leftBetaWeightedMode a r H t ε
  let U := leftBetaModeScale a r H t ε
  let A := if ε = -1 ∧ a ≤ 2 then a-1 else 1
  let q : ℝ := 3/1000000
  have U₀ : 0 ≤ U := by
    have A₀ : 0 ≤ A := by unfold A; split_ifs <;> linarith only [ha]
    exact A₀.trans (leftBetaModeScale_ge hN ha hr hc hH ht)
  have H₀ : 0 ≤ H := (neg_pos.mpr hc).le
  have R := (betaClockNorm_large_ray hN ⟨H₀,hH⟩ ht).2.1
  have e := exp_leftBetaRayRate_small R
  have q₀ : 0 ≤ q := by unfold q; norm_num
  have q₁ : q < 1 := by unfold q; norm_num
  have bd (k : ℕ) : ‖f k‖ ≤ (60*U)*q^k := by
    have m := norm_leftBetaMode_high_le hN ha hr hc hH ht hε V V₀ k
    have d : 2*(k:ℝ)+1 ≤ (3:ℝ)^k := by exact_mod_cast oddFrequency_le_three_pow k
    have r : Real.exp (-leftBetaRayRate H t*(k:ℝ)) ≤ (1/1000000:ℝ)^k := by
      rw [mul_comm,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le e k
    unfold f
    rw [norm_leftBetaWeightedMode]
    calc
      _ ≤ (1/1000000:ℝ)^k*(60*(2*(k:ℝ)+1)*U) :=
        mul_le_mul r m (norm_nonneg _) (pow_nonneg (by norm_num) _)
      _ ≤ (1/1000000:ℝ)^k*(60*(3:ℝ)^k*U) := by
        gcongr
      _ = _ := by
        rw [show q = (1/1000000:ℝ)*3 by unfold q; ring,mul_pow]
        ring
  have s0 : Summable (fun k : ℕ => (60*U)*q^k) := (summable_geometric_of_lt_one q₀ q₁).mul_left _
  have sn : Summable (fun k => ‖f k‖) :=
    s0.of_norm_bounded (fun k => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact bd k)
  have sf : Summable f := sn.of_norm_bounded (fun _ => le_rfl)
  have sT : Summable (fun k : ℕ => ‖f (k+1)‖) := (summable_nat_add_iff 1).2 sn
  have sQ : Summable (fun k : ℕ => (60*U)*q^(k+1)) := (summable_nat_add_iff 1).2 s0
  have tail : ‖∑' k : ℕ, f (k+1)‖ ≤ (1/1000)*U := by
    apply (norm_tsum_le_tsum_norm sT).trans
    apply (sT.tsum_le_tsum (fun k => bd (k+1)) sQ).trans
    calc
      _ = (60*U*q)*(∑' k : ℕ, q^k) := by
        rw [← tsum_mul_left]
        exact tsum_congr (fun k => by rw [pow_succ]; ring)
      _ ≤ _ := by
        rw [tsum_geometric_of_lt_one q₀ q₁]
        have b : (60*q)*(1-q)⁻¹ ≤ (1/1000:ℝ) := by norm_num [q]
        linarith only [mul_le_mul_of_nonneg_left b U₀]
  have z : f 0 = leftBetaMode a r H t ε 0 := by simp [f,leftBetaWeightedMode]
  have P := leftBetaPrincipal_projection hN ha hr hc hH ht hε V V₀
  have J := (abs_le.mp ((abs_re_le_norm _).trans tail)).1
  have K := leftBetaModeScale_ge (ε := ε) hN ha hr hc hH ht
  refine ⟨sn,?_⟩
  rw [sf.tsum_eq_zero_add,z,add_re]
  change (19/100:ℝ)*A ≤ _
  linarith only [P,J,K,U₀]

end GLZ.WaveNodes
