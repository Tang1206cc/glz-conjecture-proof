module

public import GLZ.ComplexReflectionDensity
public import GLZ.PositiveContourIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The fixed contour gives a holomorphic extension of the exterior
moment throughout a neighborhood of the positive oscillatory scales. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory Metric
open scoped Topology

noncomputable def complexBrokenMoment (A B : ℝ) (N : ℕ) (b : ℂ) : ℂ :=
  complexContourIntegral A B N (fun v => shiftedPoint v 0) (Iic 0) b+
    complexContourIntegral A B N (shiftedPoint 0) (Icc 0 (Real.pi/2)) b*I+
    complexContourIntegral A B N Complex.ofReal (Ioi 0) b

private theorem both_damping {D : ℂ} {U : ℝ} {s : ℂ}
    (h : ∀ η : ℂ, |η.im| ≤ |s.im| → U ≤ (D+η).im) :
    U ≤ D.im ∧ U ≤ (D+s).im := by
  have h₀ : |(0:ℂ).im| ≤ |s.im| := by
    simpa only [zero_im,abs_zero] using abs_nonneg s.im
  exact ⟨by simpa only [add_zero] using h 0 h₀,h s le_rfl⟩

private theorem local_contour_rates {A B : ℝ} {b : ℂ} (hb : b ∈ positiveContourDomain A B) :
    ∃ r > 0, ∃ k > 0, ∀ w ∈ ball b (2*r), 0 < w.re ∧
      ContourDamping A B w (k/2) (k/4) (fun v => shiftedPoint v 0) (Iic 0) ∧
      ContourDamping A B w (k/2) (k/4) (shiftedPoint 0) (Icc 0 (Real.pi/2)) ∧
      ContourDamping A B w (k/2) (k/4) Complex.ofReal (Ioi 0) := by
  let D := contourDampingWidth A B
  let ν (w : ℂ) := (complexNu A B w).re
  let k := min (D b/2) (min (ν b/2) ((1-ν b)/2))
  have rb : 0 < b.re := hb.1
  have dp : 0 < D b := hb.2.2.2
  have np : 0 < ν b := hb.2.1
  have nu : ν b < 1 := hb.2.2.1
  have kp : 0 < k := lt_min (half_pos dp) (lt_min (half_pos np) (half_pos (sub_pos.mpr nu)))
  have kD : k < D b := (min_le_left _ _).trans_lt (half_lt_self dp)
  have kN : k < ν b := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self np)
  have kU : k < 1-ν b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self (sub_pos.mpr nu))
  have cN : Continuous ν := continuous_re.comp (continuous_complexNu A B)
  have e₁ := continuous_re.continuousAt.tendsto.eventually (eventually_gt_nhds rb)
  have e₂ := (continuousAt_contourDampingWidth A B rb).tendsto.eventually (eventually_gt_nhds kD)
  have e₃ := cN.continuousAt.tendsto.eventually (eventually_gt_nhds kN)
  have e₄ := (continuous_const.sub cN).continuousAt.tendsto.eventually (eventually_gt_nhds kU)
  have ev : ∀ᶠ w in 𝓝 b, 0 < w.re ∧ k < D w ∧ k < ν w ∧ k < 1-ν w := by
    filter_upwards [e₁,e₂,e₃,e₄] with w h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨ε,hε,U⟩ := Metric.eventually_nhds_iff.mp ev
  let r := ε/2
  refine ⟨r,half_pos hε,k,kp,?_⟩
  intro w hw
  have E : 2*r = ε := by unfold r; ring
  rw [E] at hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := U (mem_ball.mp hw)
  have left {v : ℝ} (hv : v ≤ 0) :
      k/2+(k/4)*|v| ≤ D w+2*(1-ν w)*|v| := by
    have Q := mul_le_mul_of_nonneg_right (show k/4 ≤ 2*(1-ν w) by linarith only [h₄,kp]) (abs_nonneg v)
    linarith only [h₂,kp,Q]
  have right (v : ℝ) :
      k/2+(k/4)*|v| ≤ D w+2*ν w*|v| := by
    have Q := mul_le_mul_of_nonneg_right (show k/4 ≤ 2*ν w by linarith only [h₃,kp]) (abs_nonneg v)
    linarith only [h₂,kp,Q]
  have bridge {v : ℝ} (hv : v ∈ Icc (0:ℝ) (Real.pi/2)) : k/2+(k/4)*|v| ≤ D w := by
    have q : |v| ≤ 2 := by rw [abs_of_nonneg hv.1]; linarith [hv.2,Real.pi_lt_four]
    linarith only [h₂,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ k/4)]
  refine ⟨h₁,?_,?_,?_⟩
  · intro v hv
    exact both_damping fun _ hη => (left hv).trans (complex_left_damping (B := B) hv hη)
  · intro v hv
    exact both_damping fun _ hη => (bridge hv).trans (complex_bridge_damping (B := B) hv hη)
  · intro v hv
    exact both_damping fun _ hη => (right v).trans (complex_right_damping (B := B) hv.le hη)

theorem complexBrokenMoment_analyticOnNhd {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {N : ℕ} (hN : 2 ≤ N) :
    AnalyticOnNhd ℂ (complexBrokenMoment A B N) (positiveContourDomain A B) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_positiveContourDomain A B)
  intro b hb
  obtain ⟨r,rp,k,kp,R⟩ := local_contour_rates hb
  have pos (w : ℂ) (hw : w ∈ ball b (2*r)) := (R w hw).1
  have A₀ : Continuous (fun v => shiftedPoint v 0) := by unfold shiftedPoint; fun_prop
  have B₀ : Continuous (shiftedPoint 0) := by unfold shiftedPoint; fun_prop
  unfold complexBrokenMoment
  exact (((complexContourIntegral_differentiableAt hA hB hN A₀ measurableSet_Iic rp
    (half_pos kp) (show 0 < k/4 by positivity) pos (fun w hw => (R w hw).2.1)).add
    ((complexContourIntegral_differentiableAt hA hB hN B₀ measurableSet_Icc rp (half_pos kp)
      (show 0 < k/4 by positivity) pos (fun w hw => (R w hw).2.2.1)).mul_const I)).add
    (complexContourIntegral_differentiableAt hA hB hN continuous_ofReal measurableSet_Ioi rp
      (half_pos kp) (show 0 < k/4 by positivity) pos (fun w hw => (R w hw).2.2.2))).differentiableWithinAt

theorem complexBrokenMoment_real {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N) :
    complexBrokenMoment A B N (b:ℂ) = brokenContourMoment A B b N 1 := by
  have hA := hB.trans hAB
  obtain ⟨r,rp,k,kp,R⟩ := local_contour_rates (ofReal_mem_positiveContourDomain hB hAB hb hν)
  have rates := R (b:ℂ) (mem_ball_self (by positivity : 0 < 2*r))
  have A₀ : Continuous (fun v => shiftedPoint v 0) := by unfold shiftedPoint; fun_prop
  have B₀ : Continuous (shiftedPoint 0) := by unfold shiftedPoint; fun_prop
  have equality {P : ℝ → ℂ} (cP : Continuous P) {S : Set ℝ} (hS : MeasurableSet S)
      (hR : ContourDamping A B (b:ℂ) (k/2) (k/4) P S) :
      complexContourIntegral A B N P S (b:ℂ) = scaledContourIntegral A B b N 1 P S := by
    unfold complexContourIntegral scaledContourIntegral
    have J := complexReflectionDensity_integrable hA hB hN cP hS rates.1 (half_pos kp)
      (show 0 < k/4 by positivity) hR
    rw [integral_prod _ J]
    simp_rw [complexReflectionDensity_real A B hb.le]
  unfold complexBrokenMoment brokenContourMoment
  rw [equality A₀ measurableSet_Iic rates.2.1,equality B₀ measurableSet_Icc rates.2.2.1,
    equality continuous_ofReal measurableSet_Ioi rates.2.2.2]

end GLZ.PositivePhase
