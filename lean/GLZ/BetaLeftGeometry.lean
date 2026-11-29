module

public import GLZ.BetaClockWindow
public import GLZ.BetaProjection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Quantitative geometry of the common Beta ray in the left time
window, including the delicate case where the two wave speeds coalesce. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Complex GLZ.NegativeClock

noncomputable def betaClockNorm (H : ℝ) : ℝ := Real.sqrt (H^2+Real.pi^2)

theorem betaClockNorm_pos (H : ℝ) : 0 < betaClockNorm H := by
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos Real.pi_pos))

theorem betaClockNorm_sq (H : ℝ) :
    betaClockNorm H^2 = H^2+Real.pi^2 := Real.sq_sqrt (by positivity)

theorem betaClockNorm_small {N H : ℝ} (hN : 400 ≤ N) (hH : H ∈ Icc (0:ℝ) (Real.log (16*N))) :
    betaClockNorm H^2 ≤ N/4 := by
  let u := Real.sqrt N/20
  have np : 0 < N := by linarith
  have up : 0 < u := div_pos (Real.sqrt_pos.mpr np) (by norm_num)
  have s : Real.sqrt N^2 = N := Real.sq_sqrt np.le
  have u₁ : 1 ≤ u := by
    have h : (20:ℝ) ≤ Real.sqrt N := (Real.le_sqrt (by norm_num) np.le).mpr (by linarith)
    unfold u
    linarith
  have base : Real.log (6400:ℝ) < 9 := by
    apply (Real.log_lt_iff_lt_exp (show (0:ℝ) < 6400 by norm_num)).mpr
    have e : Real.exp (9:ℝ) = (Real.exp 1)^9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have lo : (27/10:ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (show (6400:ℝ) < (27/10:ℝ)^9 by norm_num).trans
      (pow_lt_pow_left₀ lo (by norm_num) (by decide : (9:ℕ) ≠ 0))
  have f : 16*N = 6400*u^2 := by unfold u; nlinarith only [s]
  have b : Real.log (16*N) ≤ (9/20)*Real.sqrt N := by
    rw [f,Real.log_mul (show (6400:ℝ) ≠ 0 by norm_num) (pow_ne_zero 2 up.ne'),Real.log_pow,
      show (9/20:ℝ)*Real.sqrt N = 9*u by unfold u; ring]
    have l := Real.log_le_sub_one_of_pos up
    push_cast
    linarith only [base,l,u₁]
  have q := pow_le_pow_left₀ hH.1 (hH.2.trans b) 2
  rw [mul_pow,s] at q
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
  rw [betaClockNorm_sq]
  linarith only [q,p,hN]

theorem betaClockNorm_large_ray {N H t : ℝ} (hN : 400 ≤ N)
    (hH : H ∈ Icc (0:ℝ) (Real.log (16*N))) (ht : (N+1/2)/(2*betaClockNorm H) ≤ t) :
    20 ≤ t ∧ betaClockNorm H ≤ t/2 ∧ 2*Real.pi ≤ Real.pi*t/betaClockNorm H := by
  let ρ := betaClockNorm H
  have rp : 0 < ρ := betaClockNorm_pos _
  have h : ρ^2 ≤ N/4 := betaClockNorm_small hN hH
  have T : N+1/2 ≤ (2*ρ)*t := by
    have q := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) rp)).mp ht
    exact q.trans_eq (mul_comm _ _)
  have R : ρ ≤ t/2 := by
    have q : (2*ρ)*(2*ρ) ≤ (2*ρ)*t := by nlinarith only [h,T]
    rw [mul_comm (2*ρ) t] at q
    linarith only [(mul_le_mul_iff_left₀ (show 0 < 2*ρ by positivity)).mp q]
  have tp : 0 ≤ t := by linarith
  have A : 20 ≤ t := by
    have h₁ := mul_le_mul_of_nonneg_right R (by linarith : 0 ≤ 2*t)
    apply (sq_le_sq₀ (by norm_num) tp).mp
    nlinarith only [hN,T,h₁]
  have B : 2*Real.pi ≤ Real.pi*t/ρ := by
    apply (le_div_iff₀ rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left R Real.pi_pos.le]
  exact ⟨A,R,B⟩

theorem log_trapezoid_bound {a : ℝ} (ha : 1 ≤ a) :
    Real.log a ≤ (a^2-1)/(2*a) := by
  let F (x : ℝ) := (x^2-1)/(2*x)-Real.log x
  have D (x : ℝ) (hx : 0 < x) : HasDerivAt F ((x-1)^2/(2*x^2)) x := by
    have h := ((((hasDerivAt_id x).pow 2).sub_const 1).div ((hasDerivAt_id x).const_mul 2)
      (by positivity : 2*x ≠ 0)).sub (Real.hasDerivAt_log hx.ne')
    change HasDerivAt F _ x at h
    convert h using 1
    simp only [Pi.pow_apply,id_eq,mul_one]
    field_simp [hx.ne'] <;> ring
  have M : MonotoneOn F (Ici (1:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    · exact fun x hx => (D x (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (D x (zero_lt_one.trans_le (interior_subset hx))).hasDerivWithinAt
    · intro x hx
      have xp : 0 < x := zero_lt_one.trans_le (interior_subset hx)
      positivity
  have h := M (show (1:ℝ) ∈ Ici (1:ℝ) by simp) ha ha
  have E : F 1 = 0 := by norm_num [F]
  rw [E] at h
  exact sub_nonneg.mp h

private theorem correction_le_small_parameter {a r : ℝ} (ha : 1 ≤ a) (ha₂ : a ≤ 2)
    (hr : 0 ≤ r) (hr₂ : r ≤ 1/2) : correction a r ≤ 1/3 := by
  have ap : 0 < a := zero_lt_one.trans_le ha
  have C : Continuous (NegativeClock.rate a) := by
    unfold NegativeClock.rate
    fun_prop (disch := intro t; positivity)
  have K (t : ℝ) (ht : t ∈ Icc 0 r) : NegativeClock.rate a t ≤ 2/3 := by
    have h : 1 ≤ Real.sqrt (1+4*a*t/(1+a)^2) := Real.one_le_sqrt.mpr (by
      have tp : 0 ≤ t := ht.1
      linarith only [show 0 ≤ 4*a*t/(1+a)^2 by positivity])
    unfold NegativeClock.rate
    apply (div_le_iff₀ (by positivity)).mpr
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+a by positivity)
    nlinarith only [q,ha₂]
  have I := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr
    (C.intervalIntegrable 0 r) (continuous_const.intervalIntegrable 0 r)
    (g := fun _ => (2/3:ℝ)) K
  rw [intervalIntegral.integral_const] at I
  simp only [sub_zero,smul_eq_mul] at I
  unfold correction
  linarith only [I,hr₂]

theorem normalized_clock_gap_bounds {a r : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ≤ 0) :
    let D := clock a r-a*clock a⁻¹ r
    let H := -clock a r
    0 ≤ D/(a-1)-H ∧ D/(a-1)-H ≤ 83/60 := by
  have ap : 0 < a := by linarith
  have b : 0 < a-1 := by linarith
  let B := (1+a)*Real.log a/(a-1)
  have B₁ : 2 ≤ B := (le_div_iff₀ b).mpr (by simpa only [add_comm 1 a] using log_lower ha.le)
  have B₂ : B ≤ 9/4 := by
    have h := mul_le_mul_of_nonneg_left (log_trapezoid_bound ha.le)
      (show 0 ≤ 1+a by positivity)
    have e : (1+a)*((a^2-1)/(2*a)) = (a-1)*((1+a)^2/(2*a)) := by field_simp; ring
    rw [e] at h
    have p : (1+a)^2/(2*a) ≤ 9/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*a)).mpr
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos b.le (sub_nonpos.mpr ha₂),ha₂]
    exact ((div_le_iff₀ b).mpr (by simpa only [mul_comm] using h)).trans p
  have C₁ := (correction_bounds ap hr.le).1
  have C₂ : correction a r ≤ 1/3 :=
    correction_le_small_parameter ha.le ha₂ hr.le (radius_lt_half_of_clock_nonpos ha.le hr hc).le
  have F₁ : 0 ≤ Real.log (normalizer a) := Real.log_nonneg (normalizer_ge_one ha.le)
  have F₂ : Real.log (normalizer a) ≤ 4/5 := by
    have e := (log_normalizer_difference ap ha₂).1
    have p := log_lower (show (1:ℝ) ≤ 3/2 by norm_num)
    have E : Real.log (normalizer 2) = 2-3*Real.log (3/2) := by
      norm_num [normalizer,Real.log_exp]
    rw [E] at e
    linarith only [p,e]
  dsimp only
  rw [clock_reciprocal_gap ap hr]
  have E : ((1+a)*Real.log a-(a-1)*(Real.log r+2))/(a-1)- -clock a r =
      B-2+Real.log (normalizer a)+correction a r := by
    rw [clock,Real.log_mul (show normalizer a ≠ 0 from (Real.exp_pos _).ne') hr.ne']
    unfold B
    field_simp [b.ne'] <;> ring
  rw [E]
  constructor <;> linarith only [B₁,B₂,C₁,C₂,F₁,F₂]

end GLZ.WaveNodes
