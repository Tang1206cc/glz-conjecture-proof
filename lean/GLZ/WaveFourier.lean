module

public import GLZ.WeightedPoisson
public import GLZ.WaveGammaBounds
public import GLZ.WaveHyperAnalytic
public import GLZ.NegativeRadii

/-! Evaluation of the exact two-wave interpolation on the odd-frequency
lattice. This is the identity to which the sign estimates apply. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set
open GLZ.Binet GLZ.AlternatingPoisson

noncomputable def normalizedAmplitude (b r : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (logAmplitude b s)*hyperFactor b r s

noncomputable def growthConstant (b : ℝ) : ℝ :=
  Real.exp (3*Real.pi/4+max 0 (-(Real.log b)/2))

noncomputable def logScale (b r : ℝ) : ℝ :=
  -Real.log (NegativeClock.normalizer b*r)

theorem normalizedAmplitude_bound {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    {s : ℂ} (hs : 0 < s.re) :
    ‖normalizedAmplitude b r s‖ ≤ growthConstant b*Real.exp (r*‖s‖) := by
  have f : ‖hyperFactor b r s‖ ≤ Real.exp (r*‖s‖) := by
    have h := (norm_add_le (hyperFactor b r s-1) (1:ℂ))
    rw [sub_add_cancel, norm_one] at h
    linarith [norm_hyperFactor_sub_one_le hb hr hs]
  rw [normalizedAmplitude, norm_mul, norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr (logAmplitude_re_le hb hs)) f
    (norm_nonneg _) (Real.exp_pos _).le

theorem normalizedAmplitude_differentiableOn {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    DifferentiableOn ℂ (normalizedAmplitude b r) {s | 0 < s.re} := by
  intro s hs
  have ha : 0 < ((b:ℂ)*s).re := by simpa [mul_re] using mul_pos hb hs
  have HB : ((b:ℂ)+1) = ((b+1:ℝ):ℂ) := by push_cast; rfl
  have hB : 0 < (((b:ℂ)+1)*s).re := by
    rw [HB]
    simpa [mul_re] using mul_pos (show 0 < b+1 by positivity) hs
  have A := (moment_deriv ha 0).differentiableAt.comp s
    (show DifferentiableAt ℂ (fun z => (b:ℂ)*z) s by fun_prop)
  have B := (moment_deriv hB 0).differentiableAt.comp s
    (show DifferentiableAt ℂ (fun z => ((b:ℂ)+1)*z) s by fun_prop)
  have D : DifferentiableAt ℂ (logAmplitude b) s :=
    A.sub (moment_deriv hs 0).differentiableAt |>.sub B
  exact (D.cexp.mul (hyperFactor_differentiableAt hb hr hs)).differentiableWithinAt

private theorem real_power_to_exponential (N : ℕ) {x : ℝ} (hx : 0 < x) :
    x^(NegativeClock.shape N-1) = x^N*Real.exp (-(Real.log x)/2) := by
  have eq : NegativeClock.shape N-1 = (N:ℝ)+(-1/2) := by unfold NegativeClock.shape; ring
  rw [eq, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_def_of_pos hx]
  congr 2
  ring

private theorem integer_wave {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (N j : ℕ) :
    Complex.exp (prefactorLog b:ℂ)*
      weightedWave (normalizedAmplitude b r) (NegativeClock.shape N) (logScale b r) (j+1) =
      (-1:ℂ)^(j+1)*((j:ℂ)+1)^N*interpolatedAmplitude b r ((j+1:ℕ):ℂ) := by
  let q : ℝ := (j:ℝ)+1
  have qp : 0 < q := by dsimp [q]; positivity
  have eq : (q:ℂ) = ((j+1:ℕ):ℂ) := by simp [q]
  have e₂ : Complex.exp ((Real.pi:ℂ)*(q:ℂ)*I) = (-1:ℂ)^(j+1) := by
    rw [eq, show (Real.pi:ℂ)*((j+1:ℕ):ℂ)*I = ((j+1:ℕ):ℂ)*((Real.pi:ℂ)*I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have L := amplitude_eq_normalized hb hr (show 0 < (q:ℂ).re by simpa using qp)
  have e : Complex.exp (log (q:ℂ)/ (-(2:ℂ))) = (Real.exp (-(Real.log q)/2):ℂ) := by
    rw [ofReal_exp, ← ofReal_log qp.le]
    congr 1
    push_cast
    ring
  rw [← show (q:ℂ) = (j:ℂ)+1 by simp [q]]
  change Complex.exp (prefactorLog b:ℂ)*
    weightedWave (normalizedAmplitude b r) (NegativeClock.shape N) (logScale b r) q =
    (-1:ℂ)^(j+1)*((q:ℂ)^N)*interpolatedAmplitude b r ((j+1:ℕ):ℂ)
  rw [← eq, L, weightedWave, normalizedAmplitude, wave, max_eq_left qp.le,
    real_power_to_exponential N qp, ofReal_mul, ofReal_pow, exp_add, e₂,
    logScale, ofReal_neg, neg_neg]
  have h : -(Complex.log (q:ℂ)/2) = log (q:ℂ)/(-(2:ℂ)) := by ring
  rw [sub_eq_add_neg, h, exp_add, exp_add, exp_add, e]
  ring

theorem positive_integer_support {f : ℂ → ℂ} {m H : ℝ} (hm : 1 < m) :
    (∑' k : ℤ, weightedWave f m H (k:ℝ)) =
      ∑' j : ℕ, weightedWave f m H ((j:ℝ)+1) := by
  let e (j : ℕ) : ℤ := (j:ℤ)+1
  have he : Function.Injective e := fun i j h => by
    change (i:ℤ)+1 = (j:ℤ)+1 at h
    exact_mod_cast add_right_cancel h
  have z (k : ℤ) (hk : k ∉ range e) : weightedWave f m H (k:ℝ) = 0 := by
    have nonpos : k ≤ 0 := by
      by_contra! hp
      have z := Int.toNat_of_nonneg hp.le
      have one : 1 ≤ k.toNat := by omega
      apply hk
      refine ⟨k.toNat-1,?_⟩
      dsimp only [e]
      rw [Int.natCast_sub one]
      push_cast
      omega
    simp [weightedWave, wave_zero hm (show (k:ℝ) ≤ 0 by exact_mod_cast nonpos)]
  have sub : Function.support (fun k : ℤ => weightedWave f m H (k:ℝ)) ⊆ range e := by
    intro k hk
    by_contra hn
    exact (Function.mem_support.mp hk) (z k hn)
  simpa only [e, Int.cast_add, Int.cast_one, Int.cast_natCast] using (he.tsum_eq sub).symm

theorem term_sum_interpolated_of_summable {b r : ℝ} (hb : 0 < b) {N : ℕ} {v : ℝ}
    (hs : Summable (fun ij : ℕ×ℕ => term N b v r ij.1 ij.2)) :
    (((∑' ij : ℕ × ℕ, term N b v r ij.1 ij.2):ℝ):ℂ) =
      ∑' j : ℕ, (-1:ℂ)^(j+1)*((v:ℂ)*((j:ℂ)+1))^N*
        interpolatedAmplitude b r ((j+1:ℕ):ℂ) := by
  have S := (hasSum_ofReal.mpr hs.hasSum).summable
  rw [ofReal_tsum, S.tsum_prod]
  apply tsum_congr
  intro j
  rw [amplitude_nat hb, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [term, ofReal_mul, ofReal_pow, ofReal_add, ofReal_neg, ofReal_one, ofReal_natCast]
  ring

noncomputable def fourierMode (N : ℕ) (b r : ℝ) (k : ℤ) : ℂ :=
  let W := frequency (logScale b r) (k:ℝ)
  let M := NegativeClock.shape N
  W⁻¹^(M:ℂ)*WeightedLaplace.scaled (normalizedAmplitude b r) M W

/-- One exact velocity contribution written wholly on the odd-frequency
lattice. The factor `v^N` retains the sign of the slow branch. -/
theorem term_sum_fourier {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (small : r*Real.exp (1+r) < 1) {N : ℕ} (hN : 0 < N) (v : ℝ)
    (hHalf : 2*r ≤ logScale b r) :
    (((∑' ij : ℕ × ℕ, term N b v r ij.1 ij.2):ℝ):ℂ) =
      (v:ℂ)^N*Complex.exp (prefactorLog b:ℂ)*
      (∑' k : ℤ, fourierMode N b r k) := by
  simp only [fourierMode]
  let M := NegativeClock.shape N
  have hm : 1 < M := by
    dsimp [M, NegativeClock.shape]
    have h : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let H := logScale b r
  have hp : r < H := by change 2*r ≤ H at hHalf; linarith
  have P := tsum_weightedWave (f := normalizedAmplitude b r) (H := H) hm hr.le hp hHalf
    (Real.exp_pos _).le (normalizedAmplitude_differentiableOn hb hr.le)
    (fun _ hs => normalizedAmplitude_bound hb hr.le hs)
  rw [term_sum_interpolated_of_summable hb (term_summable hb hr.le small N v), ← P, positive_integer_support hm, ← tsum_mul_left]
  apply tsum_congr
  intro j
  let z := weightedWave (normalizedAmplitude b r) M H ((j:ℝ)+1)
  have E := integer_wave hb hr N j
  change Complex.exp (prefactorLog b:ℂ)*z = _ at E
  change _ = (v:ℂ)^N*Complex.exp (prefactorLog b:ℂ)*z
  rw [mul_assoc ((v:ℂ)^N) (Complex.exp (prefactorLog b:ℂ)) z, E, mul_pow]
  ring

/-- The spectral pencil itself, after combining the two exact weighted
Fourier series on the common near-origin domain. -/
theorem pencil_two_fourier_waves {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (small : r*Real.exp (1+r) < 1) {N : ℕ} (hN : 0 < N)
    (fast : 2*r ≤ logScale a r) (slow : 2*r ≤ logScale a⁻¹ r) :
    (1+r)^(2*N+1)*
      (((((a/(a-1):ℝ):ℂ)^N*Complex.exp (prefactorLog a:ℂ))*(∑' k : ℤ, fourierMode N a r k))+
       (((-(1/(a-1)):ℝ):ℂ)^N*Complex.exp (prefactorLog a⁻¹:ℂ))*
         (∑' k : ℤ, fourierMode N a⁻¹ r k)).re =
      -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  have ap : 0 < a := by linarith
  have bp : 0 < a⁻¹ := inv_pos.mpr ap
  rw [← term_sum_fourier ap hr small hN _ fast, ← term_sum_fourier bp hr small hN _ slow,
    ← ofReal_add, ofReal_re]
  have A := term_summable ap hr.le small N (a/(a-1))
  have B := term_summable bp hr.le small N (-(1/(a-1)))
  rw [← A.tsum_add B]
  exact pencil_two_waves ha hr.le small hN

end GLZ.WaveNodes
