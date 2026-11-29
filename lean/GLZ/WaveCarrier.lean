module

public import GLZ.NearOriginFourier

/-! Exact phase and relative modulus of the complex power multiplying
a Gamma average. Both use the branch on the right half-plane. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.AlternatingPoisson GLZ.NegativeClock GLZ.PoissonWeights

noncomputable def positiveFrequency (H : ℝ) (k : ℕ) : ℂ :=
  frequency H ((k:ℝ)+1)

@[simp] theorem positiveFrequency_re (H : ℝ) (k : ℕ) : (positiveFrequency H k).re = H := by
  simp [positiveFrequency, frequency, Complex.mul_re]

@[simp] theorem positiveFrequency_im (H : ℝ) (k : ℕ) :
    (positiveFrequency H k).im = Real.pi*(2*(k:ℝ)+1) := by
  simp [positiveFrequency, frequency, Complex.mul_im]
  ring

theorem norm_positiveFrequency_sq (H : ℝ) (k : ℕ) :
    ‖positiveFrequency H k‖^2 = H^2+Real.pi^2*(2*(k:ℝ)+1)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, positiveFrequency_re, positiveFrequency_im]
  ring

theorem positiveFrequency_ne (H : ℝ) (k : ℕ) : positiveFrequency H k ≠ 0 := by
  intro hz
  have hi := positiveFrequency_im H k
  rw [hz, zero_im] at hi
  exact (mul_pos Real.pi_pos (by positivity)).ne' hi.symm

theorem arg_positiveFrequency {H : ℝ} (hH : 0 < H) (k : ℕ) :
    (positiveFrequency H k).arg = Real.arctan (Real.pi*(2*(k:ℝ)+1)/H) := by
  let W := positiveFrequency H k
  have h : |W.arg| < Real.pi/2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa only [W, positiveFrequency_re]))
  calc
    W.arg = Real.arctan (Real.tan W.arg) := (Real.arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2).symm
    _ = _ := by rw [tan_arg]; simp only [W, positiveFrequency_re, positiveFrequency_im]

/-- Polar representation of the inverse carrier power. -/
theorem inverse_cpow_polar {W : ℂ} (hW : 0 < W.re) (M : ℝ) :
    W⁻¹^(M:ℂ) = ((‖W‖^(-M):ℝ):ℂ)*Complex.exp (I*((-M*W.arg:ℝ):ℂ)) := by
  have n : W ≠ 0 := fun h => hW.ne' (by rw [h,zero_re])
  have h := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hW)
  have ap : W.arg ≠ Real.pi := by
    intro e
    rw [e, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos]
  rw [cpow_def_of_ne_zero (inv_ne_zero n), Complex.log_inv W ap,
    Real.rpow_def_of_pos (norm_pos_iff.mpr n), ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [neg_mul, Complex.mul_re, Complex.log_re, Complex.log_im]
  · simp [neg_mul, Complex.mul_im, Complex.log_re, Complex.log_im]
    ring

/-- Multiplication by the target parity leaves only the clock error. -/
theorem carrier_at_fourier_probe {N j : ℕ} (hN : 400 ≤ N) (hl : cut N < j) (hj : j ≤ N)
    {a : ℝ} (ha : 1 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    let H := logScale a r
    let W := positiveFrequency H 0
    let M := shape N
    let θ := M*(Real.arctan (Real.pi/(-clock a r))-Real.arctan (Real.pi/H))
    (-1:ℂ)^j*W⁻¹^(M:ℂ) =
      ((‖W‖^(-M):ℝ):ℂ)*Complex.exp (I*(θ:ℂ)) := by
  let r := probe N a ha j
  let H := logScale a r
  let W := positiveFrequency H 0
  let M := shape N
  let θ := M*(Real.arctan (Real.pi/(-clock a r))-Real.arctan (Real.pi/H))
  have hp : 0 < H := by
    have h := (near_origin_size hN ha.le (probe_pos N j ha) hH).2
    change 8 ≤ H at h
    linarith
  have angle := clock_angle_at_fourier_probe hN hl hj ha hH
  change M*Real.arctan (Real.pi/(-clock a r)) = (j:ℝ)*Real.pi at angle
  have arg : W.arg = Real.arctan (Real.pi/H) := by
    simpa [W] using arg_positiveFrequency hp 0
  have e : (j:ℝ)*Real.pi-M*W.arg = θ := by
    rw [arg, ← angle]
    dsimp only [θ]
    ring
  change (-1:ℂ)^j*W⁻¹^(M:ℂ) = _*Complex.exp (I*(θ:ℂ))
  rw [inverse_cpow_polar (show 0 < W.re by simpa only [W, positiveFrequency_re]) M,
    ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, mul_left_comm,
    ← Complex.exp_add]
  congr 2
  rw [← e]
  push_cast
  ring

/-- Absolute size of a higher odd carrier relative to the first. -/
theorem carrier_weight (N : ℕ) (H : ℝ) (k : ℕ) :
    ‖(positiveFrequency H (k+1))⁻¹^(shape N:ℂ)‖ =
      ‖positiveFrequency H 0‖^(-shape N)*PoissonWeights.weight N H k := by
  let u := ‖positiveFrequency H 0‖
  let v := ‖positiveFrequency H (k+1)‖
  let m := shape N
  have up : 0 < u := norm_pos_iff.mpr (positiveFrequency_ne H 0)
  have vp : 0 < v := norm_pos_iff.mpr (positiveFrequency_ne H (k+1))
  have u2 : u^2 = H^2+Real.pi^2 := by
    simpa [u] using norm_positiveFrequency_sq H 0
  have v2 : v^2 = H^2+Real.pi^2*(2*(k:ℝ)+3)^2 := by
    dsimp only [v]
    rw [norm_positiveFrequency_sq]
    push_cast
    ring
  have w : PoissonWeights.weight N H k = (u/v)^m := by
    rw [PoissonWeights.weight, ← u2, ← v2, ← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg up.le vp.le)]
    congr 1
    dsimp [m,shape]
    ring
  rw [norm_cpow_real,norm_inv]
  change v⁻¹^m = u^(-m)*PoissonWeights.weight N H k
  rw [w, Real.rpow_neg up.le, Real.div_rpow up.le vp.le, Real.inv_rpow vp.le,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos up _).ne', one_mul]

end GLZ.WaveNodes
