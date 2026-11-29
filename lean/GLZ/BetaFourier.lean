module

public import GLZ.BetaDecay
public import GLZ.BinetScale
public import GLZ.WaveFourier
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.HalfPlane

/-! Absolute summability and the odd-frequency formula throughout the
negative-clock range of the two radial transforms. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet GLZ.NegativeClock GLZ.AlternatingPoisson Filter Set
open scoped Topology

noncomputable def centeredCoeff (b r : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (betaGammaLog b s)*centeredBeta (betaParameter b r) (((b:ℂ)+1)*s)

noncomputable def centeredWaveAmplitude (b r : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (Complex.log s/2)*centeredCoeff b r s

noncomputable def betaGammaBound (b : ℝ) : ℝ :=
  (|Real.log b-Real.log 1|+|Real.log 1-Real.log 2|)/2

theorem norm_centeredCoeff_le {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ‖centeredCoeff b r s‖ ≤ Real.exp (betaGammaBound b)*Real.pi := by
  let u := ((b:ℂ)+1)*s
  have up : 0 < u.re := by
    simpa only [u,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_pos (show 0 < b+1 by positivity) hs
  have A := norm_scaled_moment_difference hb one_pos hs
  have B := norm_scaled_moment_difference one_pos (by norm_num : 0 < (2:ℝ)) up
  simp only [ofReal_one,one_mul,ofReal_ofNat] at A B
  have E : (betaGammaLog b s).re ≤ betaGammaBound b := by
    have h : betaGammaLog b s = (moment 0 ((b:ℂ)*s)-moment 0 s)+(moment 0 u-moment 0 (2*u)) := by
      dsimp only [betaGammaLog,u]
      ring
    rw [h]
    exact (re_le_norm _).trans ((norm_add_le _ _).trans (by
      dsimp only [betaGammaBound]
      linarith [A,B]))
  rw [centeredCoeff,norm_mul,norm_exp]
  exact mul_le_mul (Real.exp_le_exp.mpr E) (norm_centeredBeta_le _ up.le)
    (norm_nonneg _) (Real.exp_pos _).le

private theorem sqrt_exp_log (t : ℝ) (ht : 0 < t) :
    Real.exp (Real.log t/2) = Real.sqrt t := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht]
  congr 1
  ring

theorem norm_centeredWaveAmplitude_le {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ}
    (hs : 0 < s.re) {h : ℝ} (hh : 0 < h) :
    ‖centeredWaveAmplitude b r s‖ ≤
      (Real.exp (betaGammaBound b)*Real.pi*(1+h⁻¹))*Real.exp (h*‖s‖) := by
  have s0 : 0 < ‖s‖ := hs.trans_le (re_le_norm _)
  have e : (Complex.log s/2).re = Real.log ‖s‖/2 := by
    rw [show Complex.log s/2 = ((1/2:ℝ):ℂ)*Complex.log s by push_cast; ring]
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,Complex.log_re]
    ring
  have w : ‖s‖ ≤ h⁻¹*Real.exp (h*‖s‖) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hh).mpr
    linarith [Real.add_one_le_exp (h*‖s‖)]
  have b : Real.sqrt ‖s‖ ≤ (1+h⁻¹)*Real.exp (h*‖s‖) := calc
    _ ≤ 1+‖s‖ := by nlinarith [Real.sq_sqrt s0.le,sq_nonneg (Real.sqrt ‖s‖-1)]
    _ ≤ Real.exp (h*‖s‖)+h⁻¹*Real.exp (h*‖s‖) :=
      add_le_add (Real.one_le_exp_iff.mpr (mul_nonneg hh.le s0.le)) w
    _ = _ := by ring
  rw [centeredWaveAmplitude,norm_mul,norm_exp,e,sqrt_exp_log _ s0]
  refine (mul_le_mul b (norm_centeredCoeff_le hb r hs) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem centeredWaveAmplitude_differentiableOn {b : ℝ} (hb : 0 < b) (r : ℝ) :
    DifferentiableOn ℂ (centeredWaveAmplitude b r) {s | 0 < s.re} := by
  intro s hs'
  have hs : 0 < s.re := hs'
  let u (z : ℂ) := ((b:ℂ)+1)*z
  have up : 0 < (u s).re := by
    simpa only [u,← ofReal_one,← ofReal_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      using mul_pos (show 0 < b+1 by positivity) hs
  have moment_comp {v : ℂ → ℂ} (hv : 0 < (v s).re) (hd : DifferentiableAt ℂ v s) :
      DifferentiableAt ℂ (fun z => moment 0 (v z)) s :=
    (moment_deriv hv 0).differentiableAt.comp s hd
  have A : DifferentiableAt ℂ (fun z => moment 0 ((b:ℂ)*z)) s := by
    apply moment_comp _ (by fun_prop)
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hb hs
  have B : DifferentiableAt ℂ (fun z => moment 0 (u z)) s := moment_comp up (by unfold u; fun_prop)
  have C : DifferentiableAt ℂ (fun z => moment 0 (2*u z)) s := by
    apply moment_comp _ (by unfold u; fun_prop)
    simpa only [mul_re,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero]
      using mul_pos (by norm_num : 0 < (2:ℝ)) up
  have D : DifferentiableAt ℂ (betaGammaLog b) s :=
    ((A.sub (moment_deriv hs 0).differentiableAt).add B).sub C
  have E : DifferentiableAt ℂ (fun z => centeredBeta (betaParameter b r) (u z)) s :=
    ((centeredBeta_differentiableOn (betaParameter b r)).differentiableAt ((isOpen_re_gt 0).mem_nhds up)).comp s
      (by unfold u; fun_prop)
  have L := ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hs))).div_const 2).cexp
  exact (L.mul (D.cexp.mul E)).differentiableWithinAt

private theorem norm_residue_term {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (N : ℕ) (v : ℝ) (j k : ℕ) :
    ‖term N b v r j k‖ =
      (|v|^N*((j:ℝ)+1)^N)*(beta b j*r^(j+1)*(gamma b j k*r^k)) := by
  rw [term,Real.norm_eq_abs]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hr,
    abs_of_pos (show (0:ℝ) < j+1 by positivity),abs_of_pos (beta_pos hb _),
    abs_of_pos (gamma_pos hb _ _),mul_pow]
  ring

private theorem norm_amplitude_clock {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    ‖interpolatedAmplitude b r s‖ ≤
      (Real.exp (betaConstantLog b)*(Real.exp (betaGammaBound b)*Real.pi))*Real.exp (clock b r*s.re) := by
  rw [interpolatedAmplitude_centered_beta hb hr hs,
    Complex.exp_add (((clock b r:ℂ)*s+(betaConstantLog b:ℂ))) (betaGammaLog b s),mul_assoc]
  change ‖Complex.exp ((clock b r:ℂ)*s+(betaConstantLog b:ℂ))*centeredCoeff b r s‖ ≤ _
  rw [norm_mul,Complex.exp_add,norm_mul,norm_exp,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,ofReal_re]
  refine (mul_le_mul_of_nonneg_left (norm_centeredCoeff_le hb r hs) (by positivity)).trans_eq ?_
  ring

/-- The two indices in each residue may be regrouped whenever its exact
clock is negative. The majorant sums the positive offset coefficients
before applying the Gamma/Beta amplitude bound. -/
theorem term_summable_of_clock_neg {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : clock b r < 0)
    (N : ℕ) (v : ℝ) : Summable (fun ij : ℕ × ℕ => term N b v r ij.1 ij.2) := by
  let f (ij : ℕ×ℕ) := ‖term N b v r ij.1 ij.2‖
  have S : Summable f := by
    apply (summable_prod_of_nonneg (fun ij => norm_nonneg (term N b v r ij.1 ij.2))).mpr
    constructor
    · intro j
      let C := (|v|^N*((j:ℝ)+1)^N)*(beta b j*r^(j+1))
      have Cp : 0 ≤ C := by
        dsimp only [C]
        exact mul_nonneg (by positivity) (mul_nonneg (beta_pos hb j).le (by positivity))
      have H := (Real.summable_pow_div_factorial (((j:ℝ)+1)*r)).mul_left C
      apply H.of_nonneg_of_le (fun k => norm_nonneg _) _
      intro k
      have g := mul_le_mul_of_nonneg_right (gamma_le_exp_term hb j k) (pow_nonneg hr.le k)
      dsimp only [f]
      rw [norm_residue_term hb hr,← mul_assoc]
      change C*(gamma b j k*r^k) ≤ _
      refine (mul_le_mul_of_nonneg_left g Cp).trans_eq ?_
      simp only [mul_pow]
      ring
    · let C := Real.exp (betaConstantLog b)*(Real.exp (betaGammaBound b)*Real.pi)
      let ρ := Real.exp (clock b r)
      have P : ‖ρ‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos (clock b r)).le]
        exact Real.exp_lt_one_iff.mpr hc
      have m := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^N*ρ^n) 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one N P)
      apply (m.mul_left (|v|^N*C)).of_nonneg_of_le (fun j => tsum_nonneg fun _ => norm_nonneg _) _
      intro j
      have E : (∑' k : ℕ, f (j,k)) =
          (|v|^N*((j:ℝ)+1)^N)*(interpolatedAmplitude b r ((j+1:ℕ):ℂ)).re := by
        rw [amplitude_nat hb,← ofReal_tsum,ofReal_re,← tsum_mul_left]
        exact tsum_congr (norm_residue_term hb hr N v j)
      rw [E]
      have Jr : (((j+1:ℕ):ℂ)).re = (j:ℝ)+1 := by
        simp only [Nat.cast_add,Nat.cast_one,add_re,natCast_re,one_re]
      have Jp : 0 < (((j+1:ℕ):ℂ)).re := by rw [Jr]; positivity
      have B := (re_le_norm (interpolatedAmplitude b r ((j+1:ℕ):ℂ))).trans
        (norm_amplitude_clock hb hr Jp)
      rw [Jr] at B
      have p : 0 ≤ |v|^N*((j:ℝ)+1)^N := by positivity
      refine (mul_le_mul_of_nonneg_left B p).trans_eq ?_
      dsimp only [C,ρ]
      rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
      rw [mul_comm (clock b r)]
      ring
  exact S.of_norm_bounded (fun _ => le_rfl)

noncomputable def centeredFourierMode (N : ℕ) (b r : ℝ) (k : ℤ) : ℂ :=
  let W := frequency (-clock b r) (k:ℝ)
  let M := NegativeClock.shape N
  W⁻¹^(M:ℂ)*WeightedLaplace.scaled (centeredWaveAmplitude b r) M W

private theorem centered_wave_at_integer {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (N j : ℕ) :
    Complex.exp (betaConstantLog b:ℂ)*
      weightedWave (centeredWaveAmplitude b r) (NegativeClock.shape N) (-clock b r) ((j:ℝ)+1) =
      (-1:ℂ)^(j+1)*((j:ℂ)+1)^N*interpolatedAmplitude b r ((j+1:ℕ):ℂ) := by
  let x := (j:ℝ)+1
  have xp : 0 < x := by dsimp [x]; positivity
  have x0 : 0 < (x:ℂ).re := by rw [ofReal_re]; exact xp
  have xN : (x:ℂ) = ((j+1:ℕ):ℂ) := by simp [x]
  have e : Complex.exp ((Real.pi:ℂ)*(x:ℂ)*I) = (-1:ℂ)^(j+1) := by
    rw [xN,show (Real.pi:ℂ)*((j+1:ℕ):ℂ)*I = ((j+1:ℕ):ℂ)*((Real.pi:ℂ)*I) by ring,
      Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have p : ((x^(NegativeClock.shape N-1):ℝ):ℂ)*Complex.exp (Complex.log (x:ℂ)/2) = (x:ℂ)^N := by
    rw [← Complex.ofReal_log xp.le,← ofReal_ofNat,← ofReal_div,← ofReal_exp,← ofReal_mul,← ofReal_pow]
    congr 1
    rw [show Real.log x/2 = Real.log x*(1/2) by ring,← Real.rpow_def_of_pos xp,
      ← Real.rpow_add xp,show NegativeClock.shape N-1+1/2 = (N:ℝ) by unfold NegativeClock.shape; ring,
      Real.rpow_natCast]
  rw [show (j:ℂ)+1 = (x:ℂ) by simp [x]]
  change Complex.exp (betaConstantLog b:ℂ)*
    weightedWave (centeredWaveAmplitude b r) (NegativeClock.shape N) (-clock b r) x =
    (-1:ℂ)^(j+1)*(x:ℂ)^N*interpolatedAmplitude b r ((j+1:ℕ):ℂ)
  rw [← xN,interpolatedAmplitude_centered_beta hb hr x0,weightedWave,wave,max_eq_left xp.le,
    ofReal_neg,neg_neg,Complex.exp_add,e,centeredWaveAmplitude,centeredCoeff]
  rw [Complex.exp_add (((clock b r:ℂ)*(x:ℂ)+(betaConstantLog b:ℂ))) (betaGammaLog b (x:ℂ)),
    Complex.exp_add ((clock b r:ℂ)*(x:ℂ)) (betaConstantLog b:ℂ)]
  calc
    _ = (((x^(NegativeClock.shape N-1):ℝ):ℂ)*Complex.exp (Complex.log (x:ℂ)/2))*
        ((-1:ℂ)^(j+1)*Complex.exp ((clock b r:ℂ)*(x:ℂ))*Complex.exp (betaConstantLog b:ℂ)*
          Complex.exp (betaGammaLog b (x:ℂ))*centeredBeta (betaParameter b r) (((b:ℂ)+1)*(x:ℂ))) := by ring
    _ = _ := by rw [p]; ring

/-- Exact Poisson expansion for one velocity throughout its negative
clock domain. -/
theorem term_sum_centered_fourier {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : clock b r < 0)
    {N : ℕ} (hN : 0 < N) (v : ℝ) :
    (((∑' ij : ℕ×ℕ, term N b v r ij.1 ij.2):ℝ):ℂ) =
      (v:ℂ)^N*Complex.exp (betaConstantLog b:ℂ)*(∑' k : ℤ, centeredFourierMode N b r k) := by
  let H := -clock b r
  let h := H/4
  let M := NegativeClock.shape N
  let C := Real.exp (betaGammaBound b)*Real.pi*(1+h⁻¹)
  have hp : 0 < H := neg_pos.mpr hc
  have ht : 0 < h := by dsimp [h]; positivity
  have hm : 1 < M := by
    dsimp [M,NegativeClock.shape]
    linarith [(show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN)]
  have P := tsum_weightedWave (f := centeredWaveAmplitude b r) (H := H) (r := h) (C := C)
    hm ht.le (by dsimp [h]; linarith) (by dsimp [h]; linarith)
    (by
      dsimp only [C]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le Real.pi_pos.le)
        (add_nonneg zero_le_one (inv_nonneg.mpr ht.le))) (centeredWaveAmplitude_differentiableOn hb r)
    (fun _ hs => norm_centeredWaveAmplitude_le hb r hs ht)
  simp only [centeredFourierMode]
  rw [term_sum_interpolated_of_summable hb (term_summable_of_clock_neg hb hr hc N v),
    ← P,positive_integer_support hm,← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [mul_assoc ((v:ℂ)^N),centered_wave_at_integer hb hr,mul_pow]
  ring

/-- The exact summed Beta representation for the spectral pencil in the
window where both clocks are strictly negative. -/
theorem pencil_two_centered_fourier {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) (fast : clock a r < 0) (slow : clock a⁻¹ r < 0) :
    (1+r)^(2*N+1)*(
      (((a/(a-1):ℝ):ℂ)^N*Complex.exp (betaConstantLog a:ℂ))*(∑' k : ℤ, centeredFourierMode N a r k)+
       (((-(1/(a-1)):ℝ):ℂ)^N*Complex.exp (betaConstantLog a⁻¹:ℂ))*
         (∑' k : ℤ, centeredFourierMode N a⁻¹ r k)).re =
      -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  have ap : 0 < a := by linarith
  have bp : 0 < a⁻¹ := inv_pos.mpr ap
  rw [← term_sum_centered_fourier ap hr fast hN _,← term_sum_centered_fourier bp hr slow hN _,
    ← ofReal_add,ofReal_re]
  have A := term_summable_of_clock_neg ap hr fast N (a/(a-1))
  have B := term_summable_of_clock_neg bp hr slow N (-(1/(a-1)))
  rw [← A.tsum_add B]
  exact pencil_two_waves_of_summable ha hN A B

end GLZ.WaveNodes
