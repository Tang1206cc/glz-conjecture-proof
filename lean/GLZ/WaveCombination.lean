module

public import GLZ.WaveBranch
public import GLZ.WaveModePair
public import GLZ.PoissonBounds

/-! Combine the conjugate Fourier sums on one scale. The slow-branch
coefficient includes both the velocity and the Gamma prefactor. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.AlternatingPoisson

noncomputable def combinedAmplitude (N : ℕ) (a r : ℝ) (k : ℕ) : ℂ :=
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  meanAmplitude a r M (positiveFrequency H k) +
    (-1:ℂ)^N*slowRatio M (Real.log a) H H' k *
      meanAmplitude a⁻¹ r M (positiveFrequency H' k)

noncomputable def combinedMode (N : ℕ) (a r : ℝ) (k : ℕ) : ℂ :=
  (positiveFrequency (logScale a r) k)⁻¹^(shape N:ℂ)*combinedAmplitude N a r k

private theorem prefactor_reciprocal {a : ℝ} (ha : 0 < a) :
    prefactorLog a⁻¹ = prefactorLog a-Real.log a/2 := by
  have e : a⁻¹+1 = (a+1)/a := by field_simp; ring
  rw [prefactorLog,Real.log_inv,e,Real.log_div (by positivity : a+1 ≠ 0) ha.ne',prefactorLog]
  ring

private theorem coefficient_reciprocal (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (-(1/(a-1)))^N*Real.exp (prefactorLog a⁻¹) =
      ((a/(a-1))^N*Real.exp (prefactorLog a))*(-1)^N*Real.exp (-(shape N*Real.log a)) := by
  have ap : 0 < a := by linarith
  have e : -(1/(a-1)) = (a/(a-1))*(-1)*a⁻¹ := by field_simp [sub_ne_zero.mpr ha.ne']
  have expN : Real.exp (-((N:ℝ)*Real.log a)) = (a⁻¹)^N := by
    rw [neg_mul_eq_mul_neg,Real.exp_nat_mul,Real.exp_neg,Real.exp_log ap]
  rw [e,mul_pow,mul_pow,prefactor_reciprocal ap,
    show prefactorLog a-Real.log a/2 = prefactorLog a+(-(Real.log a/2)) by ring,
    show -(shape N*Real.log a) = -((N:ℝ)*Real.log a)+-(Real.log a/2) by unfold shape; ring,
    Real.exp_add,Real.exp_add,expN]
  ring

private theorem slow_power {M p H H' : ℝ} (hH : 0 < H) (hH' : 0 < H') (k : ℕ) :
    ((Real.exp (-(M*p)):ℝ):ℂ)*(positiveFrequency H' k)⁻¹^(M:ℂ) =
      (positiveFrequency H k)⁻¹^(M:ℂ)*slowRatio M p H H' k := by
  have nr (x : ℝ) (hx : 0 < x) : (positiveFrequency x k).arg ≠ Real.pi := by
    apply slitPlane_arg_ne_pi
    rw [mem_slitPlane_iff, positiveFrequency_re]
    exact Or.inl hx
  rw [ofReal_exp,cpow_def_of_ne_zero (inv_ne_zero (positiveFrequency_ne H' k)),
    cpow_def_of_ne_zero (inv_ne_zero (positiveFrequency_ne H k)),
    Complex.log_inv _ (nr H' hH'),Complex.log_inv _ (nr H hH),slowRatio,← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [slowExponent, ofReal_neg, ofReal_mul]
  ring

private theorem fourierMode_positive (N : ℕ) (b r : ℝ) (k : ℕ) :
    fourierMode N b r ((k:ℤ)+1) =
      (positiveFrequency (logScale b r) k)⁻¹^(shape N:ℂ)*
        (Real.Gamma (shape N):ℂ)*meanAmplitude b r (shape N) (positiveFrequency (logScale b r) k) := by
  have g : (Real.Gamma (shape N):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by unfold shape; positivity)).ne'
  simp only [fourierMode,meanAmplitude,Int.cast_add,Int.cast_natCast,Int.cast_one,positiveFrequency]
  field_simp [g]

private theorem summable_fourierMode_positive {N : ℕ} (hN : 0 < N) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (h : 2*r ≤ logScale b r) : Summable (fun j : ℕ => fourierMode N b r ((j:ℤ)+1)) :=
  (fourierMode_summable hN hb hr h).comp_injective (fun _ _ e => by omega)

private theorem sum_two_real {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (fast : 2*r ≤ logScale a r) (slow : 2*r ≤ logScale a⁻¹ r)
    (u v : ℝ) :
    ((u:ℂ)*(∑' k : ℤ, fourierMode N a r k)+(v:ℂ)*(∑' k : ℤ, fourierMode N a⁻¹ r k)).re =
      2*(∑' k : ℕ, ((u:ℂ)*fourierMode N a r ((k:ℤ)+1) +
        (v:ℂ)*fourierMode N a⁻¹ r ((k:ℤ)+1))).re := by
  let F (b : ℝ) (k : ℕ) := fourierMode N b r ((k:ℤ)+1)
  have bp : 0 < a⁻¹ := inv_pos.mpr ha
  have Su : Summable (F a) := summable_fourierMode_positive hN ha hr fast
  have Sv : Summable (F a⁻¹) := summable_fourierMode_positive hN bp hr slow
  have eq : (∑' k : ℕ, ((u:ℂ)*F a k + (v:ℂ)*F a⁻¹ k)) =
      (u:ℂ)*(∑' k : ℕ, F a k)+(v:ℂ)*(∑' k : ℕ, F a⁻¹ k) := by
    rw [(Su.mul_left (u:ℂ)).tsum_add (Sv.mul_left (v:ℂ)), tsum_mul_left, tsum_mul_left]
  change _ = 2*(∑' k : ℕ, ((u:ℂ)*F a k + (v:ℂ)*F a⁻¹ k)).re
  rw [eq]
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    real_sum_fourierMode hN ha hr fast, real_sum_fourierMode hN bp hr slow]
  dsimp only [F]
  ring

private theorem weighted_mode_pair {N : ℕ} {a r : ℝ} (ha : 1 < a)
    (fast : 0 < logScale a r) (slow : 0 < logScale a⁻¹ r) (k : ℕ) :
    let u := (a/(a-1))^N*Real.exp (prefactorLog a)
    let v := (-(1/(a-1)))^N*Real.exp (prefactorLog a⁻¹)
    (u:ℂ)*fourierMode N a r ((k:ℤ)+1)+(v:ℂ)*fourierMode N a⁻¹ r ((k:ℤ)+1) =
      ((u*Real.Gamma (shape N):ℝ):ℂ)*combinedMode N a r k := by
  dsimp only
  rw [coefficient_reciprocal N ha, fourierMode_positive, fourierMode_positive]
  simp only [ofReal_mul, ofReal_pow, ofReal_neg,ofReal_one,combinedMode,combinedAmplitude]
  let H := logScale a r
  let H' := logScale a⁻¹ r
  let M := shape N
  let K : ℂ := ((a/(a-1):ℝ):ℂ)^N*(Real.exp (prefactorLog a):ℂ)
  let V := (positiveFrequency H k)⁻¹^(M:ℂ)
  let U := (positiveFrequency H' k)⁻¹^(M:ℂ)
  let A := meanAmplitude a r M (positiveFrequency H k)
  let B := meanAmplitude a⁻¹ r M (positiveFrequency H' k)
  let G := (Real.Gamma M:ℂ)
  let R := slowRatio M (Real.log a) H H' k
  let E := (Real.exp (-(M*Real.log a)):ℂ)
  have e : E*U = V*R := slow_power fast slow k
  change (K:ℂ)*(V*G*A)+(K:ℂ)*(-1:ℂ)^N*E*(U*G*B) =
    (K:ℂ)*G*(V*(A+(-1:ℂ)^N*R*B))
  linear_combination ((K:ℂ)*(-1:ℂ)^N*G*B)*e

/-- The exact real spectral value on the near-origin window, expressed by
one positive-frequency series with a common positive scalar. -/
theorem pencil_combined_modes {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (small : r*Real.exp (1+r) < 1) {N : ℕ} (hN : 0 < N)
    (fast : 2*r ≤ logScale a r) (slow : 2*r ≤ logScale a⁻¹ r) :
    (1+r)^(2*N+1)*(2*((a/(a-1))^N*Real.exp (prefactorLog a)*Real.Gamma (shape N)))*
      (∑' k : ℕ, combinedMode N a r k).re = -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  let u := (a/(a-1))^N*Real.exp (prefactorLog a)
  let v := (-(1/(a-1)))^N*Real.exp (prefactorLog a⁻¹)
  let G := Real.Gamma (shape N)
  have eq := pencil_two_fourier_waves ha hr small hN fast slow
  have hf : (((a/(a-1):ℝ):ℂ)^N*Complex.exp (prefactorLog a:ℂ)) = (u:ℂ) := by
    dsimp only [u]
    rw [ofReal_mul,ofReal_pow,ofReal_exp]
  have hs : (((-(1/(a-1)):ℝ):ℂ)^N*Complex.exp (prefactorLog a⁻¹:ℂ)) = (v:ℂ) := by
    dsimp only [v]
    rw [ofReal_mul,ofReal_pow,ofReal_exp]
  rw [hf,hs,sum_two_real hN (zero_lt_one.trans ha) hr fast slow u v] at eq
  have S : (∑' k : ℕ, ((u:ℂ)*fourierMode N a r ((k:ℤ)+1) +
      (v:ℂ)*fourierMode N a⁻¹ r ((k:ℤ)+1))) =
      ((u*G:ℝ):ℂ)*(∑' k : ℕ, combinedMode N a r k) := by
    rw [← tsum_mul_left]
    exact tsum_congr (weighted_mode_pair ha (by linarith) (by linarith))
  rw [S, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at eq
  convert eq using 1
  ring

end GLZ.WaveNodes
