module

public import GLZ.GammaLaplace
public import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! Poisson summation for the elementary alternating Gamma model.
The half-period modulation puts the Fourier transform on odd frequencies. -/

@[expose] public section

namespace GLZ.AlternatingPoisson

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform RealInnerProductSpace

noncomputable def wave (m H : ℝ) (t : ℝ) : ℂ :=
  (((max t 0)^(m-1):ℝ):ℂ)*
    Complex.exp (-(H:ℂ)*(t:ℂ)+(Real.pi:ℂ)*(t:ℂ)*Complex.I)

noncomputable def frequency (H y : ℝ) : ℂ :=
  H+((Real.pi*(2*y-1):ℝ):ℂ)*Complex.I

theorem wave_zero {m H t : ℝ} (hm : 1 < m) (ht : t ≤ 0) : wave m H t = 0 := by
  simp [wave, max_eq_right ht, Real.zero_rpow (by linarith : m-1 ≠ 0)]

theorem wave_continuous {m : ℝ} (hm : 1 < m) (H : ℝ) : Continuous (wave m H) := by
  have p : Continuous (fun t : ℝ => (max t 0)^(m-1)) :=
    (Real.continuous_rpow_const (by linarith)).comp (continuous_id.max continuous_const)
  unfold wave
  fun_prop

theorem wave_norm {m H t : ℝ} (ht : 0 < t) :
    ‖wave m H t‖ = t^(m-1)*Real.exp (-H*t) := by
  rw [wave, max_eq_left ht.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _), norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem wave_decay {m H : ℝ} (hm : 1 < m) (hH : 0 < H) :
    wave m H =O[cocompact ℝ] (fun t : ℝ => |t|^(-2:ℝ)) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup]
  constructor
  · refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    simp [wave_zero hm ht.le]
  · apply IsBigO.of_norm_left
    have h := (isBigO_refl (fun t : ℝ => t^(m-1)) atTop).mul
      (isLittleO_exp_neg_mul_rpow_atTop hH (-1-m)).isBigO
    refine h.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
      ((eventually_gt_atTop 0).mono fun t ht => ?_)
    · exact (wave_norm ht).symm
    · simp only [← Real.rpow_add ht, abs_of_pos ht]
      rw [show m-1+(-1-m) = -2 by ring]

theorem modulated_kernel_eq (m H y : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp ((↑(-2*Real.pi*⟪t,y⟫)*I))*wave m H t =
      GammaLaplace.kernel m (frequency H y) t := by
  simp only [wave, max_eq_left ht.le, GammaLaplace.kernel]
  have e : (((t^(m-1):ℝ):ℂ)) = (t:ℂ)^((m:ℂ)-1) := by
    rw [ofReal_cpow ht.le]
    push_cast
    rfl
  rw [e, Real.inner_apply t y]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  unfold frequency
  push_cast
  ring_nf

theorem fourier_wave {m H : ℝ} (hm : 1 < m) (hH : 0 < H) (y : ℝ) :
    𝓕 (wave m H) y = (frequency H y)⁻¹^(m:ℂ)*Gamma m := by
  have hp : 0 < (frequency H y).re := by simpa [frequency] using hH
  rw [← GammaLaplace.transform_eq (by linarith : 0 < m) hp, Real.fourier_eq',
    GammaLaplace.transform, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · rw [indicator_of_mem ht, smul_eq_mul]
    exact modulated_kernel_eq m H y ht
  · rw [indicator_of_notMem ht, wave_zero hm (le_of_not_gt ht), smul_zero]

theorem norm_frequency_power_summable {m H : ℝ} (hm : 1 < m) :
    Summable (fun k : ℤ => ‖(frequency H (k:ℝ))⁻¹^(m:ℂ)‖) := by
  let F (k : ℤ) := (frequency H (k:ℝ))⁻¹^(m:ℂ)
  let g (k : ℤ) := if k=0 then ‖F 0‖ else |(k:ℝ)|^(-m)
  have support : ∀ᶠ k : ℤ in cofinite, k ≠ 0 :=
    (Set.finite_singleton (0:ℤ)).compl_mem_cofinite
  have gs : Summable g := (Real.summable_abs_int_rpow hm).congr_cofinite
    (support.mono fun k h => by simp [g,h])
  exact gs.of_nonneg_of_le (fun k => norm_nonneg (F k)) fun k => by
    by_cases hk : k = 0
    · subst k
      change ‖F 0‖ ≤ _
      simp only [g, ite_eq_left rfl, le_refl]
    · have q : |(k:ℝ)| ≤ |2*(k:ℝ)-1| := by
        by_cases s : k ≤ 0
        · have s' : (k:ℝ) ≤ 0 := by exact_mod_cast s
          rw [abs_of_nonpos s', abs_of_nonpos (by linarith : 2*(k:ℝ)-1 ≤ 0)]
          linarith
        · have s' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          rw [abs_of_nonneg (by linarith : 0 ≤ (k:ℝ)), abs_of_nonneg (by linarith : 0 ≤ 2*(k:ℝ)-1)]
          linarith
      have p : |(k:ℝ)| ≤ ‖frequency H (k:ℝ)‖ := calc
        _ ≤ |2*(k:ℝ)-1| := q
        _ ≤ Real.pi*|2*(k:ℝ)-1| :=
          le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_d2])
        _ = |(frequency H (k:ℝ)).im| := by
          simp [frequency, Complex.mul_im, abs_mul, abs_of_nonneg Real.pi_pos.le]
        _ ≤ _ := abs_im_le_norm _
      have kp : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
      have rp := Real.rpow_le_rpow_of_nonpos kp p (by linarith : -m ≤ 0)
      change ‖F k‖ ≤ g k
      dsimp only [g]
      rw [ite_eq_right hk]
      simpa only [F, norm_cpow_real, norm_inv, ← Real.rpow_neg_eq_inv_rpow] using rp

/-- Exact Poisson identity on the odd frequency lattice. -/
theorem tsum_wave {m H : ℝ} (hm : 1 < m) (hH : 0 < H) :
    (∑' k : ℤ, wave m H (k:ℝ)) =
      ∑' k : ℤ, (frequency H (k:ℝ))⁻¹^(m:ℂ)*Gamma m := by
  have n := (norm_frequency_power_summable (H := H) hm).mul_right ‖Gamma (m:ℂ)‖
  have sa : Summable (fun k : ℤ => (frequency H (k:ℝ))⁻¹^(m:ℂ)*Gamma m) :=
    (n.congr fun k => (norm_mul _ _).symm).of_norm
  have s : Summable (fun k : ℤ => 𝓕 (wave m H) (k:ℝ)) :=
    sa.congr (fun k => (fourier_wave hm hH k).symm)
  have f := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (wave_continuous hm H) (by norm_num : (1:ℝ) < 2) (wave_decay hm hH) s 0
  simpa only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, fourier_wave hm hH] using f

end GLZ.AlternatingPoisson
