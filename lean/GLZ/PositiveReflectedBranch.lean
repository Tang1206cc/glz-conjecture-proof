module

public import GLZ.PositiveTiltGammaBound
public import GLZ.AiryContourDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The two radial branches are absolutely convergent on the broken
contour. The reflected branch can be tilted independently. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.ExteriorGamma

noncomputable def branchLaplacePhase (A B b D : ℝ) (z : ℂ) : ℂ :=
  -I*(complexReflectionPhase A B b z+(D:ℂ))

noncomputable def branchDensity (A B b D : ℝ) (N : ℕ) (s : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  rotatedIntegrand (reflectionAmplitude A B b) N (branchLaplacePhase A B b D z) s t

noncomputable def branchContourIntegral (A B b D : ℝ) (N : ℕ) (s : ℂ)
    (P : ℝ → ℂ) (S : Set ℝ) : ℂ :=
  ∫ v in S, ∫ t, branchDensity A B b D N s t (P v) ∂positiveVolume

noncomputable def brokenBranchMoment (A B b D : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  branchContourIntegral A B b D N s (fun v => shiftedPoint v 0) (Iic 0)+
    branchContourIntegral A B b D N s (shiftedPoint 0) (Icc 0 (Real.pi/2))*I+
    branchContourIntegral A B b D N s Complex.ofReal (Ioi 0)

theorem branchContour_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) {s : ℂ} (hs : 0 ≤ s.re) (hs₀ : s ≠ 0) (D : ℝ)
    {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S) {W a : ℝ}
    (hW : 0 < W) (ha : 0 < a)
    (rate : ∀ v ∈ S, W+a*|v| ≤ (branchLaplacePhase A B b D (P v)*s).re) :
    Integrable (fun p : ℝ×ℝ => branchDensity A B b D N s p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume) := by
  let μ := volume.restrict S
  let M := Real.exp (|Real.log A-Real.log B|/2)
  have cA : ContinuousOn (fun t : ℝ => reflectionAmplitude A B b (s*(t:ℂ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have hp : 0 ≤ (s*(t:ℂ)).re := by
      rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact mul_nonneg hs ht.le
    have nz := mul_ne_zero hs₀ (ofReal_ne_zero.mpr ht.ne')
    have d : ContinuousAt (fun u : ℝ => s*(u:ℂ)) t := (continuous_const.mul continuous_ofReal).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => s*(u:ℂ))
      (reflectionAmplitude_differentiableAt hA hB hb hp nz).continuousAt d).continuousWithinAt
  have mA : AEStronglyMeasurable (fun p : ℝ×ℝ => reflectionAmplitude A B b (s*(p.2:ℂ)))
      (μ.prod positiveVolume) := (cA.aestronglyMeasurable measurableSet_Ioi).comp_snd
  have c : Continuous (fun p : ℝ×ℝ => (p.2:ℂ)^N*
      Complex.exp (-(branchLaplacePhase A B b D (P p.1)*s)*(p.2:ℂ))) := by
    unfold branchLaplacePhase complexReflectionPhase
    fun_prop
  have meas : AEStronglyMeasurable (fun p : ℝ×ℝ => branchDensity A B b D N s p.2 (P p.1))
      (μ.prod positiveVolume) := c.aestronglyMeasurable.mul mA
  have vpos : ∀ᵐ p ∂(μ.prod positiveVolume), p.1 ∈ S :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_fst).eventually (ae_restrict_mem hS)
  have tpos : ∀ᵐ p ∂(μ.prod positiveVolume), 0 < p.2 :=
    (QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd).eventually
      (ae_restrict_mem measurableSet_Ioi)
  apply integrable_of_gamma_damping hN hW ha (show 0 ≤ M by unfold M; positivity) meas
  filter_upwards [vpos,tpos] with p hv ht
  have hp : 0 ≤ (s*(p.2:ℂ)).re := by
    rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_nonneg hs ht.le
  have amp := norm_reflectionAmplitude_le hA hB hb hp (mul_ne_zero hs₀ (ofReal_ne_zero.mpr ht.ne'))
  have E : ‖Complex.exp (-(branchLaplacePhase A B b D (P p.1)*s)*(p.2:ℂ))‖ ≤
      Real.exp (-(W+a*|p.1|)*p.2) := by
    rw [Complex.norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (rate p.1 hv)) ht.le
  unfold branchDensity rotatedIntegrand
  rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left E (pow_nonneg ht.le _)) amp (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private theorem branchContour_change {A B b D : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {s s₀ : ℂ} (hs : 0 ≤ s.re) (hs₀ : 0 < s₀.re)
    {P : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (hR : ∀ v ∈ S, 0 < (branchLaplacePhase A B b D (P v)*s).re)
    (hR₀ : ∀ v ∈ S, 0 < (branchLaplacePhase A B b D (P v)*s₀).re) :
    s^(N+1)*branchContourIntegral A B b D N s P S =
      s₀^(N+1)*branchContourIntegral A B b D N s₀ P S := by
  unfold branchContourIntegral
  rw [← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun hS
  intro v hv
  exact rotatedLaplace_eq_from (reflectionAmplitude_differentiableAt hA hB hb)
    (norm_reflectionAmplitude_le hA hB hb) N hs₀ (hR₀ v hv) hs (hR v hv)

private theorem phase_at_one (A B b D : ℝ) (z : ℂ) :
    (branchLaplacePhase A B b D z*1).re = (complexReflectionPhase A B b z).im := by
  simp [branchLaplacePhase,mul_re]

theorem reflected_phase_at_tilt (A B b : ℝ) (z : ℂ) :
    (branchLaplacePhase A B b (reflectionShift A b) z*(1+I)).re =
      (complexReflectionPhase A B b z+(reflectionShift A b:ℂ)).re+
        (complexReflectionPhase A B b z).im := by
  rw [branchLaplacePhase,show ∀ u : ℂ, -I*u*(1+I) = ((-I)*(1+I))*u by intro; ring,
    scale_tilt_exponent,tilt_real,add_im,ofReal_im,add_zero]

theorem tilted_reflected_phase_ge {A B b v δ : ℝ} (hb : 0 ≤ b) (hAB : B ≤ A)
    (hν : 0 ≤ reflectionNu A B b) (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) :
    Real.pi*reflectionNu A B b+(complexReflectionPhase A B b (shiftedPoint v δ)).im ≤
      (branchLaplacePhase A B b (reflectionShift A b) (shiftedPoint v δ)*(1+I)).re := by
  rw [reflected_phase_at_tilt]
  exact add_le_add_left (reflection_shift_real_lower hb hAB hν hδ) _

theorem broken_reflected_branch_tilt {A B b : ℝ} (hB : 0 < B) (hAB : B < A)
    (hb : 0 < b) (hν : reflectionNu A B b < 1) (N : ℕ) :
    brokenBranchMoment A B b (reflectionShift A b) N 1 =
      (1+I)^(N+1)*brokenBranchMoment A B b (reflectionShift A b) N (1+I) := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let D := reflectionShift A b
  let L (v : ℝ) := shiftedPoint v 0
  let M := shiftedPoint 0
  let J := Icc (0:ℝ) (Real.pi/2)
  have hA := hB.trans hAB
  have np : 0 < ν := by unfold ν reflectionNu; positivity
  have wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  have nl : 0 ≤ 2*(1-ν) := by linarith
  have r₁L (v : ℝ) (hv : v ∈ Iic (0:ℝ)) :
      0 < (branchLaplacePhase A B b D (L v)*1).re := by
    rw [phase_at_one]
    exact wp.trans_le ((le_add_of_nonneg_right (mul_nonneg nl (abs_nonneg v))).trans
      (shifted_left_im_lower hv))
  have r₁M (v : ℝ) (_ : v ∈ J) : 0 < (branchLaplacePhase A B b D (M v)*1).re := by
    rw [phase_at_one,shifted_bridge_im]; exact wp
  have r₁R (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      0 < (branchLaplacePhase A B b D (v:ℂ)*1).re := by
    rw [phase_at_one,shifted_right_im]
    exact add_pos_of_pos_of_nonneg wp (mul_nonneg (by positivity) hv.le)
  have U (v δ : ℝ) (hδ : δ ∈ J)
      (r : 0 < (branchLaplacePhase A B b D (shiftedPoint v δ)*1).re) :
      0 < (branchLaplacePhase A B b D (shiftedPoint v δ)*(1+I)).re := by
    rw [phase_at_one] at r
    exact (add_pos (mul_pos Real.pi_pos np) r).trans_le (tilted_reflected_phase_ge hb.le hAB.le np.le hδ)
  have lr := branchContour_change hA hB hb N (D := D) (P := L) (by simp) (by simp)
    measurableSet_Iic r₁L (fun v hv => U v 0 ⟨le_rfl,Real.pi_div_two_pos.le⟩ (r₁L v hv))
  have mr := branchContour_change hA hB hb N (D := D) (P := M) (by simp) (by simp)
    measurableSet_Icc r₁M (fun v hv => U 0 v hv (r₁M v hv))
  have rr := branchContour_change hA hB hb N (D := D) (P := Complex.ofReal) (s₀ := 1+I)
    (by simp) (by simp)
    measurableSet_Ioi r₁R (fun v hv => by
      rw [← shiftedPoint_real v]
      apply U v (Real.pi/2) ⟨Real.pi_div_two_pos.le,le_rfl⟩
      simpa only [shiftedPoint_real] using r₁R v hv)
  simp only [one_pow,one_mul] at lr mr rr
  change branchContourIntegral A B b D N 1 L (Iic 0)+branchContourIntegral A B b D N 1 M J*I+
      branchContourIntegral A B b D N 1 Complex.ofReal (Ioi 0) = _
  rw [lr,mr,rr]
  dsimp only [brokenBranchMoment,D,L,M,J]
  ring

theorem sinh_ge_linear_cubic {x : ℝ} (hx : 0 ≤ x) : x+x^3/6 ≤ Real.sinh x := by
  rw [Real.sinh_eq_tsum]
  have h := (Real.hasSum_sinh x).summable.sum_le_tsum (Finset.range 2)
    (fun n _ => div_nonneg (pow_nonneg hx _) (by positivity))
  norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
  exact h

theorem reflected_left_cubic_rate {A B b v : ℝ} (hb : 0 ≤ b) (hAB : B ≤ A)
    (hν : reflectionNu A B b ∈ Icc (0:ℝ) 1) (hv : v ≤ 0) :
    reflectionClock A B b+Real.pi*reflectionNu A B b+|v|^3/3 ≤
      (branchLaplacePhase A B b (reflectionShift A b) (shiftedPoint v 0)*(1+I)).re := by
  have K := tilted_reflected_phase_ge hb hAB hν.1 (v := v)
    (δ := 0) ⟨le_rfl,Real.pi_div_two_pos.le⟩
  have H := sinh_ge_linear_cubic (neg_nonneg.mpr hv)
  rw [Real.sinh_neg] at H
  rw [abs_of_nonpos hv]
  unfold shiftedPoint at K ⊢
  rw [(reflectionPhase_parts A B b v 0).2,Real.cos_zero,mul_one] at K
  have L := mul_nonneg (sub_nonneg.mpr hν.2) (neg_nonneg.mpr hv)
  nlinarith only [K,H,L]

end GLZ.PositivePhase
