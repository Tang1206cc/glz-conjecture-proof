module

public import GLZ.NegativeRadii
public import GLZ.PoissonWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! In the small-radius Fourier window the phase of the first frequency
is close to the phase specified by the exact negative-axis clock. -/

@[expose] public section

namespace GLZ.PoissonWeights

open Real

private theorem arctan_change {u v : ℝ} (huv : u ≤ v) :
    arctan v-arctan u ≤ v-u := by
  have derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t-arctan t) (1-1/(1+x^2)) x :=
    (hasDerivAt_id x).sub (hasDerivAt_arctan x)
  have M : Monotone fun x : ℝ => x-arctan x := by
    apply monotone_of_deriv_nonneg (fun x => (derivative x).differentiableAt)
    intro x
    rw [(derivative x).deriv]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x]))
  have h := M huv
  dsimp at h
  linarith

private theorem exp_eight_lt : exp 8 < (6400:ℝ) := by
  have H : exp 8 = (exp 1)^8 := by rw [← exp_nat_mul]; norm_num
  rw [H]
  calc
    _ ≤ (11/4:ℝ)^8 := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ < _ := by norm_num

theorem near_origin_size {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hsmall : log (16*(N:ℝ)) ≤ -log (NegativeClock.normalizer a*r)) :
    r ≤ (16*(N:ℝ))⁻¹ ∧ 8 ≤ -log (NegativeClock.normalizer a*r) := by
  have h400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have Kp : 0 < NegativeClock.normalizer a := exp_pos _
  have T : log (NegativeClock.normalizer a*r) ≤ -log (16*(N:ℝ)) := by linarith
  have e := exp_le_exp.mpr T
  rw [exp_log (mul_pos Kp hr), exp_neg, exp_log (by positivity)] at e
  refine ⟨(le_mul_of_one_le_left hr.le (NegativeClock.normalizer_ge_one ha)).trans e, ?_⟩
  apply le_trans _ hsmall
  exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [exp_eight_lt])

/-- When H = -log(Kr) is at least log(16N), the clock correction changes
the first Fourier phase by less than 0.004 radians. -/
theorem clock_phase_error {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hsmall : log (16*(N:ℝ)) ≤ -log (NegativeClock.normalizer a*r)) :
    let H := -log (NegativeClock.normalizer a*r)
    let M := NegativeClock.shape N
    let θ := M*(arctan (Real.pi/(-NegativeClock.clock a r))-arctan (Real.pi/H))
    0 ≤ θ ∧ θ < 1/250 := by
  let K := NegativeClock.normalizer a
  let H := -log (K*r)
  let M := NegativeClock.shape N
  let δ := NegativeClock.correction a r
  have h400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have δb := NegativeClock.correction_bounds (by linarith : 0 < a) hr.le
  change 0 ≤ δ ∧ δ ≤ r at δb
  obtain ⟨rsmall,H8⟩ := near_origin_size hN ha hr hsmall
  change 8 ≤ H at H8
  have δ1 : δ ≤ 1 := δb.2.trans (rsmall.trans (inv_le_one_of_one_le₀ (by linarith)))
  have h7 : 7 ≤ H-δ := by linarith
  have Hp : 0 < H := by linarith
  have Hd : 0 < H-δ := by linarith
  have Mp : 0 < M := by dsimp [M,NegativeClock.shape]; positivity
  have Mδ : M*δ ≤ (1/15:ℝ) := by
    have L : M ≤ (16/15)*(N:ℝ) := by dsimp [M,NegativeClock.shape]; linarith
    have bound := mul_le_mul L (δb.2.trans rsmall) δb.1 (by positivity)
    convert bound using 1
    field_simp
  have cosDen : H*(H-δ) ≥ 56 := by
    exact (show (8:ℝ)*7 = 56 by norm_num) ▸ mul_le_mul H8 h7 (by norm_num) Hp.le
  have ratio : Real.pi/H ≤ Real.pi/(H-δ) :=
    div_le_div_of_nonneg_left pi_pos.le Hd (by linarith [δb.1])
  have angleNonneg := sub_nonneg.mpr (arctan_strictMono.monotone ratio)
  have eq : -NegativeClock.clock a r = H-δ := by
    dsimp [NegativeClock.clock,H,K,δ]
    ring
  change 0 ≤ M*(arctan (Real.pi/(-NegativeClock.clock a r))-arctan (Real.pi/H)) ∧
    M*(arctan (Real.pi/(-NegativeClock.clock a r))-arctan (Real.pi/H)) < 1/250
  rw [eq]
  refine ⟨mul_nonneg Mp.le angleNonneg, ?_⟩
  calc
    _ ≤ M*(Real.pi/(H-δ)-Real.pi/H) := mul_le_mul_of_nonneg_left (arctan_change ratio) Mp.le
    _ = Real.pi*(M*δ)/(H*(H-δ)) := by field_simp; ring
    _ < _ := by
      apply (div_lt_iff₀ (mul_pos Hp Hd)).mpr
      have b := mul_le_mul pi_lt_d2.le Mδ (mul_nonneg Mp.le δb.1) (by norm_num : 0 ≤ (3.15:ℝ))
      linarith

/-- At a clock probe after the initial block, the nonnegative logarithmic
coordinate meets the upper bound used in the Fourier estimates. -/
theorem window_after_cut {N j : ℕ} (hN : 400 ≤ N) (hlo : NegativeClock.cut N < j)
    (hi : j ≤ N) {a : ℝ} (ha : 1 < a)
    (hpos : 0 ≤ -log (NegativeClock.normalizer a*NegativeClock.probe N a ha j)) :
    (-log (NegativeClock.normalizer a*NegativeClock.probe N a ha j))^2 ≤ (81/16)*(N:ℝ) := by
  let L := NegativeClock.cut N
  let K := NegativeClock.normalizer a
  let R := NegativeClock.probe N a ha j
  let H := -log (K*R)
  have l10 : 10 ≤ L := (NegativeClock.cut_bounds hN).1
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have root_floor : Nat.sqrt N ≤ 2*L+1 := by dsimp [L,NegativeClock.cut]; omega
  have root_bound : sqrt (N:ℝ) ≤ (9/4)*(L:ℝ) := by
    have b := real_sqrt_lt_nat_sqrt_succ (a := N)
    have c : (Nat.sqrt N:ℝ) ≤ 2*(L:ℝ)+1 := by exact_mod_cast root_floor
    have d : (10:ℝ) ≤ L := by exact_mod_cast l10
    linarith
  have s := sq_sqrt (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have split : (N:ℝ)/L ≤ (9/4)*sqrt N := (div_le_iff₀ lp).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left root_bound (sqrt_nonneg (N:ℝ))])
  let F (i : ℕ) := NegativeClock.probe N a ha (i+1)
  have order : StrictMonoOn F (Set.Iic (N-1)) :=
    strictMonoOn_Iic_of_lt_succ fun i ii => NegativeClock.probe_succ hN (by omega) (by omega) ha
  have Flt := order (show L-1 ∈ Set.Iic (N-1) by change L-1 ≤ N-1; omega)
    (show j-1 ∈ Set.Iic (N-1) by change j-1 ≤ N-1; omega)
    (show L-1 < j-1 by omega)
  have Rlt : NegativeClock.small N a L < R := by
    dsimp only [F] at Flt
    simpa only [Nat.sub_add_cancel (show 1 ≤ L by omega),
      Nat.sub_add_cancel (show 1 ≤ j by omega),
      show NegativeClock.probe N a ha L = NegativeClock.small N a L by
        simp only [NegativeClock.probe,show L ≤ NegativeClock.cut N from le_rfl, ↓reduceIte]]
      using Flt
  have kp : 0 < K := exp_pos _
  have logSmall : K * NegativeClock.small N a L = exp (-(N:ℝ)/L) := by
    unfold NegativeClock.small
    exact mul_div_cancel₀ _ kp.ne'
  have C := strictMonoOn_log (show 0 < K*NegativeClock.small N a L by rw [logSmall]; positivity)
    (mul_pos kp (NegativeClock.probe_pos N j ha)) (mul_lt_mul_of_pos_left Rlt kp)
  rw [logSmall,log_exp] at C
  have HL : H ≤ (N:ℝ)/L := by
    rw [neg_div] at C
    simpa only [neg_neg] using neg_le_neg C.le
  change H^2 ≤ _
  have p := pow_le_pow_left₀ hpos (HL.trans split) 2
  nlinarith only [p,s]

end GLZ.PoissonWeights
