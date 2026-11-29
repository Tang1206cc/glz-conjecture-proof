module

public import GLZ.BetaLocalInverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The expression that gives the even analytic part of the Beta density
has a uniform remainder bound on the inverse-coordinate disk. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def betaInverseExponential (g : ℝ) (p : ℂ) : ℂ :=
  if g = 0 then betaLocalInverse g p else
    (Complex.exp (((g/2:ℝ):ℂ)*betaLocalInverse g p)-1)/((g/2:ℝ):ℂ)

theorem betaInverseExponential_differentiableAt {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {p : ℂ}
    (hp : ‖p‖ < 3504/10000) : DifferentiableAt ℂ (betaInverseExponential g) p := by
  have D := (betaLocalInverse_derivative hg hp).differentiableAt
  change DifferentiableAt ℂ (fun q => if g = 0 then betaLocalInverse g q else
    (Complex.exp (((g/2:ℝ):ℂ)*betaLocalInverse g q)-1)/((g/2:ℝ):ℂ)) p
  by_cases h : g = 0
  · simpa only [ite_eq_left h] using D
  · simp only [ite_eq_right h]
    fun_prop

theorem betaInverseExponential_derivative {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {p : ℂ}
    (hp : ‖p‖ < 3504/10000) :
    HasDerivAt (betaInverseExponential g)
      (Complex.exp (((g/2:ℝ):ℂ)*betaLocalInverse g p)*(betaLocalSlope g (betaLocalInverse g p))⁻¹) p := by
  let a : ℂ := ((g/2:ℝ):ℂ)
  let f := betaLocalInverse g
  have D := betaLocalInverse_derivative hg hp
  change HasDerivAt (fun q => if g = 0 then f q else (Complex.exp (a*f q)-1)/a)
    (Complex.exp (a*f p)*(betaLocalSlope g (f p))⁻¹) p
  by_cases h : g = 0
  · have az : a = 0 := by unfold a; rw [h,zero_div,ofReal_zero]
    rw [az]
    simpa only [ite_eq_left h,zero_mul,Complex.exp_zero,one_mul] using D
  · simp only [ite_eq_right h]
    have aN : a ≠ 0 := ofReal_ne_zero.mpr (div_ne_zero h (by norm_num))
    have Q := (((D.const_mul a).cexp).sub_const 1).div_const a
    convert Q using 1
    change Complex.exp (a*f p)*(betaLocalSlope g (f p))⁻¹ =
      Complex.exp (a*f p)*(a*(betaLocalSlope g (f p))⁻¹)/a
    field_simp [aN]

private theorem norm_exp_linear_error {z : ℂ} (h : ‖z‖ ≤ 71/400) :
    ‖Complex.exp z-1-z‖ ≤ (11/20:ℝ)*‖z‖^2 := by
  have T := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 2
  norm_num [Finset.sum_range_succ,Nat.factorial] at T
  have E := Real.exp_bound' (x := ‖z‖) (norm_nonneg _) (by linarith) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at E
  rw [show Complex.exp z-1-z = Complex.exp z-(1+z) by ring]
  refine T.trans ?_
  nlinarith only [E,mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖),sq_nonneg ‖z‖]

theorem norm_betaInverseExponential_sub {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {p : ℂ}
    (hp : ‖p‖ ≤ 3504/10000) :
    ‖betaInverseExponential g p-p‖ ≤ 205/1000 := by
  let w := betaLocalInverse g p
  have W := norm_betaLocalInverse_sub hg hp
  by_cases h : g = 0
  · rw [betaInverseExponential,ite_eq_left h]
    exact W.trans (by norm_num)
  let a := g/2
  let z := (a:ℂ)*w
  have ap : 0 < a := half_pos (lt_of_le_of_ne hg.1 (fun e => h e.symm))
  have aU : a ≤ 71/200 := by dsimp [a]; linarith [hg.2]
  have hW : ‖w‖ ≤ 1/2 := (betaLocalInverse_spec hg hp).1.le
  have Z : ‖z‖ = a*‖w‖ := by
    unfold z
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ap]
  have zU : ‖z‖ ≤ 71/400 := by
    rw [Z]
    linarith only [mul_le_mul aU hW (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 71/200)]
  have e : betaInverseExponential g p-w = (Complex.exp z-1-z)/(a:ℂ) := by
    rw [betaInverseExponential,ite_eq_right h]
    change (Complex.exp z-1)/(a:ℂ)-w = _
    field_simp [ofReal_ne_zero.mpr ap.ne']
    unfold z
    ring
  have B : ‖betaInverseExponential g p-w‖ ≤ (11/20:ℝ)*a*‖w‖^2 := by
    rw [e,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos ap]
    apply (div_le_iff₀ ap).mpr
    rw [show (11/20:ℝ)*a*‖w‖^2*a = (11/20:ℝ)*‖z‖^2 by rw [Z]; ring]
    exact norm_exp_linear_error zU
  have S : ‖betaInverseExponential g p-w‖ ≤ 49/1000 := calc
    _ ≤ _ := B
    _ ≤ (11/20:ℝ)*(71/200)*(1/2)^2 := by gcongr
    _ ≤ _ := by norm_num
  rw [show betaInverseExponential g p-p = (betaInverseExponential g p-w)+(w-p) by ring]
  have H := norm_add_le (betaInverseExponential g p-w) (w-p)
  change ‖w-p‖ ≤ 299/2000 at W
  linarith only [H,S,W]

end GLZ.WaveNodes
