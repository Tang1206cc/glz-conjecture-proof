module

public import GLZ.LaplaceRotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Rotation on two interior rays requires only bounds and analyticity
on the open right half-plane. A real shift supplies the boundary hypothesis
of the closed-ray rotation theorem. -/

@[expose] public section

namespace GLZ

open Complex Set Filter MeasureTheory
open scoped Topology

private theorem rotatedLaplace_tendsto_shift {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 < z.re → ‖f z‖ ≤ C)
    (n : ℕ) {w s : ℂ} (hs : 0 < s.re) (hw : 0 < (w*s).re) :
    Tendsto (fun r : ℝ => rotatedLaplace (fun z => f (z+(r:ℂ))) n w s)
      (𝓝[>] (0:ℝ)) (𝓝 (rotatedLaplace f n w s)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let L := 𝓝[>] (0:ℝ)
  let F (r : ℝ) (t : ℝ) := rotatedIntegrand (fun z => f (z+(r:ℂ))) n w s t
  let G (t : ℝ) := rotatedIntegrand f n w s t
  let M (t : ℝ) := C*(t^n*Real.exp (-(w*s).re*t))
  have S : s ≠ 0 := fun h => hs.ne' (by rw [h,zero_re])
  have rr : ∀ᶠ r in L, 0 < r := self_mem_nhdsWithin
  have tt : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have Sre (t : ℝ) : (s*(t:ℂ)).re = s.re*t := by
    simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have Cst {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 ≤ z.re) : 0 < (z+(r:ℂ)).re := by
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos hz hr
  have hm : Integrable M μ := by
    simpa only [M,add_sub_cancel_right,Real.rpow_natCast] using
      (GammaLaplace.gamma_majorant (m := (n:ℝ)+1) (by positivity) hw).const_mul C
  have hlim : Tendsto (fun r => ∫ t, F r t ∂μ) L (𝓝 (∫ t, G t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence M ?_ ?_ hm ?_
    · apply rr.mono
      intro r hr
      exact (rotatedIntegrand_integrable
        (fun {z} h _ => (df (Cst hr h)).comp z
          (show DifferentiableAt ℂ (fun w : ℂ => w+(r:ℂ)) z by fun_prop))
        (fun h _ => bf (Cst hr h)) n hs.le S hw).aestronglyMeasurable
    · filter_upwards [rr] with r hr
      filter_upwards [tt] with t ht
      have zp : 0 < (s*(t:ℂ)+(r:ℂ)).re := Cst hr (by rw [Sre]; positivity)
      have E : ‖Complex.exp (-(w*s)*(t:ℂ))‖ = Real.exp (-(w*s).re*t) := by
        rw [Complex.norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      unfold F rotatedIntegrand M
      rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le,E,mul_comm C]
      exact mul_le_mul_of_nonneg_left (bf zp) (by positivity)
    · filter_upwards [tt] with t ht
      have zp : 0 < (s*(t:ℂ)).re := by rw [Sre]; positivity
      have sl : Tendsto (fun r : ℝ => s*(t:ℂ)+(r:ℂ)) L (𝓝 (s*(t:ℂ))) := by
        have h := (tendsto_const_nhds (x := s*(t:ℂ))).add (continuous_ofReal.tendsto (0:ℝ))
        simpa only [ofReal_zero,add_zero] using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      exact ((df zp).continuousAt.tendsto.comp sl).const_mul
        ((t:ℂ)^n*Complex.exp (-(w*s)*(t:ℂ)))
  exact hlim.const_mul _

theorem rotatedLaplace_eq_open {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 < z.re → ‖f z‖ ≤ C)
    (n : ℕ) {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) (hws : 0 < (w*s).re) :
    rotatedLaplace f n w s = rotatedLaplace f n w 1 := by
  have l := rotatedLaplace_tendsto_shift df bf n hs hws
  have r := rotatedLaplace_tendsto_shift df bf n (by simp : 0 < (1:ℂ).re)
    (by simpa only [mul_one] using hw : 0 < (w*(1:ℂ)).re)
  apply tendsto_nhds_unique l
  refine (tendsto_congr' ?_).mpr r
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with a ha
  have p {z : ℂ} (hz : 0 ≤ z.re) : 0 < (z+(a:ℂ)).re := by
    rw [add_re,ofReal_re]
    exact add_pos_of_nonneg_of_pos hz ha
  exact rotatedLaplace_eq (fun {z} h _ => (df (p h)).comp z
    (show DifferentiableAt ℂ (fun w : ℂ => w+(a:ℂ)) z by fun_prop))
    (fun h _ => bf (p h)) n hw hs.le hws

end GLZ
