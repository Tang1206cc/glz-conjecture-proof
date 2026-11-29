module

public import GLZ.AlternatingPoisson
public import GLZ.WeightedLaplace
import Mathlib.Analysis.Complex.HalfPlane

/-! Exact odd-frequency expansion with a holomorphic, exponentially
bounded amplitude. The pure Gamma model is the special case f = 1. -/

@[expose] public section

namespace GLZ.AlternatingPoisson

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform RealInnerProductSpace

noncomputable def weightedWave (f : ℂ → ℂ) (m H t : ℝ) : ℂ :=
  wave m H t*f (t:ℂ)

private theorem weighted_bound {f : ℂ → ℂ} {m H r C : ℝ}
    (hm : 1 < m) (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖)) (t : ℝ) :
    ‖weightedWave f m H t‖ ≤ C*‖wave m (H-r) t‖ := by
  by_cases ht : 0 < t
  · have b := hf (t:ℂ) (by simpa using ht)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at b
    rw [weightedWave, norm_mul, wave_norm ht, wave_norm ht,
      show -(H-r)*t = -H*t+r*t by ring, Real.exp_add]
    have h := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ t^(m-1)*Real.exp (-H*t))
    convert h using 1; ring
  · simp [weightedWave, wave_zero hm (le_of_not_gt ht)]

private theorem weighted_continuous {f : ℂ → ℂ} {m H r C : ℝ}
    (hm : 1 < m) (hd : DifferentiableOn ℂ f {w | 0 < w.re})
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖)) :
    Continuous (weightedWave f m H) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have E : (fun _ : ℝ => (0:ℂ)) =ᶠ[𝓝 t] weightedWave f m H :=
      (eventually_lt_nhds ht).mono fun s hs => by simp [weightedWave, wave_zero hm hs.le]
    exact continuousAt_const.congr E
  · have Z : weightedWave f m H 0 = 0 := by simp [weightedWave, wave_zero hm le_rfl]
    change Tendsto (weightedWave f m H) (𝓝 0) (𝓝 (weightedWave f m H 0))
    rw [Z, tendsto_zero_iff_norm_tendsto_zero]
    have b := ((wave_continuous hm (H-r)).norm.const_mul C).continuousAt.tendsto (x := (0:ℝ))
    simp only [wave_zero hm le_rfl, norm_zero, mul_zero] at b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall (weighted_bound hm hf))
  · have w : (t:ℂ) ∈ ({z : ℂ | 0 < z.re} : Set ℂ) := by simpa using ht
    have cf := (hd.differentiableAt ((isOpen_re_gt 0).mem_nhds w)).continuousAt.comp
      continuous_ofReal.continuousAt
    exact (wave_continuous hm H).continuousAt.mul cf

private theorem weighted_decay {f : ℂ → ℂ} {m H r C : ℝ}
    (hm : 1 < m) (hH : r < H)
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖)) :
    weightedWave f m H =O[cocompact ℝ] (fun t : ℝ => |t|^(-2:ℝ)) := by
  have h : weightedWave f m H =O[cocompact ℝ] wave m (H-r) :=
    isBigO_iff.mpr ⟨C, Eventually.of_forall (weighted_bound hm hf)⟩
  exact h.trans (wave_decay hm (sub_pos.mpr hH))

theorem fourier_weightedWave {f : ℂ → ℂ} {m H : ℝ} (hm : 1 < m) (y : ℝ) :
    𝓕 (weightedWave f m H) y = WeightedLaplace.integral f m (frequency H y) := by
  rw [Real.fourier_eq', WeightedLaplace.integral, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · rw [indicator_of_mem ht, smul_eq_mul, weightedWave, ← mul_assoc, modulated_kernel_eq m H y ht]
  · rw [indicator_of_notMem ht]
    simp [weightedWave, wave_zero hm (le_of_not_gt ht)]

theorem summable_scaled_modes {f : ℂ → ℂ} {m H r C : ℝ}
    (hm : 1 < m) (hr : 0 ≤ r) (hH : r < H) (hHalf : 2*r ≤ H) (hC : 0 ≤ C)
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖)) :
    Summable (fun k : ℤ => (frequency H (k:ℝ))⁻¹^(m:ℂ)*
      WeightedLaplace.scaled f m (frequency H (k:ℝ))) := by
  have hp (y : ℝ) : r < (frequency H y).re := by simpa [frequency] using hH
  let D := C*(2:ℝ)^m*Real.Gamma m
  apply ((norm_frequency_power_summable (H := H) hm).mul_right D).of_norm_bounded
  intro k
  let W := frequency H (k:ℝ)
  have Q : H ≤ ‖W‖ := by simpa [W, frequency] using re_le_norm W
  have p : r < ‖W‖ := hH.trans_le Q
  have n : 0 < ‖W‖ := hr.trans_lt p
  have B : 1/2 ≤ 1-r/‖W‖ := by
    have hi : r/‖W‖ ≤ 1/2 := (div_le_iff₀ n).mpr (by linarith)
    linarith
  have invB : (1-r/‖W‖)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : 0 < (1/2:ℝ)) B
    norm_num at h
    exact h
  have b := WeightedLaplace.scaled_norm_le (by linarith : 0 < m) hr hf
    (hr.trans_lt (hp k)) p
  have d : ‖WeightedLaplace.scaled f m W‖ ≤ D := by
    apply b.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) invB (by linarith)) hC)
      (Real.Gamma_pos_of_pos (by linarith)).le
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left d (norm_nonneg _)

/-- Odd-frequency expansion for the original modulated weighted series. -/
theorem tsum_weightedWave {f : ℂ → ℂ} {m H r C : ℝ}
    (hm : 1 < m) (hr : 0 ≤ r) (hH : r < H) (hHalf : 2*r ≤ H) (hC : 0 ≤ C)
    (hd : DifferentiableOn ℂ f {w | 0 < w.re})
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖)) :
    (∑' k : ℤ, weightedWave f m H (k:ℝ)) =
      ∑' k : ℤ, (frequency H (k:ℝ))⁻¹^(m:ℂ)*WeightedLaplace.scaled f m (frequency H (k:ℝ)) := by
  have hp (y : ℝ) : r < (frequency H y).re := by simpa [frequency] using hH
  have eq (y : ℝ) := (fourier_weightedWave (f := f) (H := H) hm y).trans
    (WeightedLaplace.integral_eq_scaled (by linarith : 0 < m) hr hC hd hf (hp y))
  have hs : Summable (fun k : ℤ => 𝓕 (weightedWave f m H) (k:ℝ)) :=
    (summable_scaled_modes (H := H) hm hr hH hHalf hC hf).congr fun k => (eq k).symm
  have f := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (weighted_continuous hm hd hf) (by norm_num : (1:ℝ) < 2) (weighted_decay hm hH hf) hs 0
  simpa only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, eq] using f

end GLZ.AlternatingPoisson
