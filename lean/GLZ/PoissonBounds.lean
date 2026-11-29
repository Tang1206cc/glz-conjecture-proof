module

public import GLZ.PoissonAmplitude
public import GLZ.WaveCarrier

/-! Uniform numerical bounds for the exact Gamma averages in the
near-origin Fourier window. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.GammaExpectation Set MeasureTheory

private theorem exp_rotation_bound : Real.exp (3*Real.pi/4) ≤ 53/5 := by
  have h := Real.exp_bound' (x := (9/25:ℝ)) (n := 5)
    (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have e : Real.exp (9/25) ≤ (14334/10000:ℝ) := by linarith
  have E : Real.exp 2 = (Real.exp 1)^2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc
    _ ≤ Real.exp (2+9/25) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
    _ = (Real.exp 1)^2*Real.exp (9/25) := by rw [Real.exp_add,E]
    _ ≤ (2719/1000:ℝ)^2*(14334/10000:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2)
        e (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

theorem growthConstant_le {b : ℝ} (hb : 1/2 ≤ b) : growthConstant b ≤ 15 := by
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    (show (2:ℝ)⁻¹ ≤ b by simpa only [one_div] using hb)
  rw [Real.log_inv] at hlog
  have e : Real.exp (Real.log 2/2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
    congr 1
    ring
  have sq : Real.sqrt 2 ≤ (99/70:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have q : max 0 (-(Real.log b)/2) ≤ Real.log 2/2 := max_le (by linarith) (by linarith)
  unfold growthConstant
  calc
    _ ≤ Real.exp (3*Real.pi/4+Real.log 2/2) := Real.exp_le_exp.mpr (add_le_add_right q _)
    _ = Real.exp (3*Real.pi/4)*Real.sqrt 2 := by rw [Real.exp_add,e]
    _ ≤ (53/5:ℝ)*(99/70:ℝ) := mul_le_mul exp_rotation_bound sq (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem growthConstant_reciprocal_le {a : ℝ} (ha : 1 ≤ a) :
    growthConstant a⁻¹ ≤ (53/5:ℝ)*Real.sqrt a := by
  have ap : 0 < a := zero_lt_one.trans_le ha
  rw [growthConstant, Real.log_inv, neg_neg, max_eq_right (by linarith [Real.log_nonneg ha]),
    Real.exp_add]
  have e : Real.exp (Real.log a/2) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ap]
    congr 1
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right exp_rotation_bound (Real.sqrt_nonneg _)

private theorem exp_small_le {r : ℝ} (hr : r ≤ (1/120:ℝ)) : Real.exp r ≤ 101/100 := calc
  _ ≤ Real.exp (1/120:ℝ) := Real.exp_le_exp.mpr hr
  _ ≤ (1-(1/120:ℝ))⁻¹ := by
    simpa only [one_div] using
      (Real.exp_bound_div_one_sub_of_interval (x := (1/120:ℝ)) (by norm_num) (by norm_num))
  _ ≤ _ := by norm_num

/-- The exponential moment is almost one, uniformly over all odd modes. -/
theorem wave_moment_le {N : ℕ} (hN : 400 ≤ N) {r w : ℝ} (hr : 0 ≤ r)
    (hrN : r ≤ (16*(N:ℝ))⁻¹) (hw : 8 ≤ w) :
    r < w ∧ (1-r/w)⁻¹^(shape N) ≤ 101/100 := by
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  let t := r/w
  have wp : 0 < w := by linarith
  have t0 : 0 ≤ t := div_nonneg hr wp.le
  have npos : 0 < (128*(N:ℝ)) := by positivity
  have tt : t ≤ (128*(N:ℝ))⁻¹ := calc
    _ ≤ r/8 := div_le_div_of_nonneg_left hr (by norm_num) hw
    _ ≤ (16*(N:ℝ))⁻¹/8 := div_le_div_of_nonneg_right hrN (by norm_num)
    _ = _ := by rw [div_eq_mul_inv, ← mul_inv_rev]; congr 1; ring
  have t1 : t < 1 := tt.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have p : 0 < 1-t := sub_pos.mpr t1
  have mp : 0 < shape N := by unfold shape; positivity
  have K : (120*shape N+1)*t ≤ 1 := calc
    _ ≤ (128*(N:ℝ))*((128*(N:ℝ))⁻¹) :=
      mul_le_mul (by unfold shape; linarith) tt t0 npos.le
    _ = _ := mul_inv_cancel₀ npos.ne'
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  have hrat : (1-t)⁻¹-1 = t/(1-t) := by field_simp; ring
  rw [hrat] at hlog
  have b : shape N * Real.log ((1-t)⁻¹) ≤ 1/120 := calc
    _ ≤ shape N * (t/(1-t)) := mul_le_mul_of_nonneg_left hlog mp.le
    _ = (shape N*t)/(1-t) := by ring
    _ ≤ _ := (div_le_iff₀ p).mpr (by nlinarith only [K])
  exact ⟨(div_lt_one wp).mp t1, by rw [Real.rpow_def_of_pos (inv_pos.mpr p)]; exact exp_small_le (by simpa only [mul_comm] using b)⟩

theorem meanAmplitude_le_sixteen {N : ℕ} (hN : 400 ≤ N) {b r : ℝ} (hb : 1/2 ≤ b)
    (hr : 0 ≤ r) (hrN : r ≤ (16*(N:ℝ))⁻¹) {W : ℂ} (hW : 8 ≤ W.re) :
    ‖meanAmplitude b r (shape N) W‖ ≤ 16 := by
  obtain ⟨rW,L⟩ := wave_moment_le hN hr hrN (hW.trans (re_le_norm W))
  calc
    _ ≤ growthConstant b*(1-r/‖W‖)⁻¹^(shape N) :=
      norm_meanAmplitude_le (by linarith) hr (by unfold shape; positivity) (by linarith) rW
    _ ≤ growthConstant b*(101/100:ℝ) :=
      mul_le_mul_of_nonneg_left L (Real.exp_pos _).le
    _ ≤ (15:ℝ)*(101/100:ℝ) := mul_le_mul_of_nonneg_right (growthConstant_le hb) (by norm_num)
    _ ≤ _ := by norm_num

theorem meanAmplitude_reciprocal_bound {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 ≤ a)
    (hr : 0 ≤ r) (hrN : r ≤ (16*(N:ℝ))⁻¹) {W : ℂ} (hW : 8 ≤ W.re) :
    ‖meanAmplitude a⁻¹ r (shape N) W‖ ≤ 12*Real.sqrt a := by
  obtain ⟨rW,L⟩ := wave_moment_le hN hr hrN (hW.trans (re_le_norm W))
  calc
    _ ≤ growthConstant a⁻¹*(1-r/‖W‖)⁻¹^(shape N) :=
      norm_meanAmplitude_le (by positivity) hr (by unfold shape; positivity) (by linarith) rW
    _ ≤ growthConstant a⁻¹*(101/100:ℝ) :=
      mul_le_mul_of_nonneg_left L (Real.exp_pos _).le
    _ ≤ ((53/5:ℝ)*Real.sqrt a)*(101/100:ℝ) :=
      mul_le_mul_of_nonneg_right (growthConstant_reciprocal_le ha) (by norm_num)
    _ ≤ _ := by nlinarith only [Real.sqrt_nonneg a]

private theorem gamma_lower_tail_small {N : ℕ} (hN : 400 ≤ N) {w : ℝ}
    (hs : w ≤ (12/5)*Real.sqrt (N:ℝ)) :
    (∫ t in Ioc (0:ℝ) w, density (shape N) t) ≤ 1/1000 := by
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have s20 : 20 ≤ Real.sqrt (N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have sN : Real.sqrt (N:ℝ) ≤ (N:ℝ)/20 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr s20) (Real.sqrt_nonneg (N:ℝ)),
      Real.sq_sqrt (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  have mp : 0 < shape N := by unfold shape; positivity
  have E : Real.exp (1/2:ℝ) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := (1/2:ℝ)) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  calc
    _ ≤ Real.exp (4*w)*(1+4:ℝ)⁻¹^(shape N) := lower_tail_le mp (by norm_num)
    _ ≤ Real.exp ((1/2)*shape N)*(1+4:ℝ)⁻¹^(shape N) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by unfold shape; linarith)) (by positivity)
    _ = (Real.exp (1/2)*(1+4:ℝ)⁻¹)^(shape N) := by rw [Real.exp_mul, Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (2/5:ℝ)^(shape N) :=
      Real.rpow_le_rpow (by positivity) (by linarith [mul_le_mul_of_nonneg_right E (show 0 ≤ (1+4:ℝ)⁻¹ by positivity)]) mp.le
    _ ≤ (2/5:ℝ)^(8:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by unfold shape; linarith)
    _ ≤ _ := by rw [show (8:ℝ) = (8:ℕ) by norm_num,Real.rpow_natCast]; norm_num

theorem meanAmplitude_first_close {N : ℕ} (hN : 400 ≤ N) {b r : ℝ} (hb : 1/2 ≤ b)
    (hr : 0 ≤ r) (hrN : r ≤ (16*(N:ℝ))⁻¹) {W : ℂ} (hW : 8 ≤ W.re)
    (hwidth : ‖W‖ ≤ (12/5)*Real.sqrt (N:ℝ)) :
    ‖meanAmplitude b r (shape N) W-1‖ ≤ 1/5 := by
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have M1 : 1 < shape N := by unfold shape; linarith
  obtain ⟨rW,L⟩ := wave_moment_le hN hr hrN (hW.trans (re_le_norm W))
  have h := meanAmplitude_first_error hb hr M1 (by linarith : 0 < W.re) rW
  have s20 : 20 ≤ Real.sqrt (N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have frac : ‖W‖/(shape N-1) ≤ 1/8 := by
    apply (div_le_iff₀ (by linarith : 0 < shape N-1)).mpr
    unfold shape
    nlinarith only [hwidth,s20,Real.sq_sqrt (Nat.cast_nonneg N : 0 ≤ (N:ℝ))]
  have b1 := mul_le_mul_of_nonneg_left frac (by norm_num : 0 ≤ (11/9:ℝ))
  rw [← mul_div_assoc] at b1
  have e : Real.exp r ≤ 101/100 := exp_small_le (hrN.trans <|
    (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith))
  have g := mul_le_mul (growthConstant_le hb) e (Real.exp_pos _).le (by norm_num : 0 ≤ (15:ℝ))
  have K : growthConstant b*Real.exp r+1 ≤ 17 := by linarith
  have Kp : 0 ≤ growthConstant b*Real.exp r+1 := by unfold growthConstant; positivity
  have tail := gamma_lower_tail_small hN hwidth
  have b3 : (growthConstant b*Real.exp r+1)*(∫ t in Ioc (0:ℝ) ‖W‖, density (shape N) t) ≤ 17/1000 := calc
    _ ≤ (growthConstant b*Real.exp r+1)*(1/1000:ℝ) := mul_le_mul_of_nonneg_left tail Kp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right K (show 0 ≤ (1/1000:ℝ) by norm_num)]
  linarith [h,b1,L,b3]

/-- The fast first frequency and the first frequencies with reciprocal
parameters in the interval `1/2 ≤ b ≤ 2` meet the same width bound. -/
theorem first_frequency_width {N : ℕ} (hN : 400 ≤ N) {H H' : ℝ} (_hH : 0 ≤ H)
    (hW : H^2 ≤ (81/16)*(N:ℝ)) (h' : 0 ≤ H') (hgap : H' ≤ H+2) :
    ‖positiveFrequency H' 0‖ ≤ (12/5)*Real.sqrt (N:ℝ) := by
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  let s := Real.sqrt (N:ℝ)
  have hs : s^2 = (N:ℝ) := Real.sq_sqrt (by positivity)
  have s20 : 20 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : H ≤ (9/4)*s := by
    exact le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) (by nlinarith only [hW,hs])
  have h2 : H' ≤ (47/20)*s := by linarith
  have h3 := pow_le_pow_left₀ h' h2 2
  have p10 : Real.pi^2 ≤ 10 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) (show 0 ≤ 3.15+Real.pi by positivity)]
  have q : ‖positiveFrequency H' 0‖^2 = H'^2+Real.pi^2 := by
    simpa using norm_positiveFrequency_sq H' 0
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  nlinarith only [h3,q,p10,n400,hs]

end GLZ.WaveNodes
