module

public import GLZ.PositiveReflectionMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The main and reflected radial branches separate on the same broken
contour. The imaginary projection of the main branch is the real
Schläfli integral with the positive Gamma weight. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.ExteriorGamma

private theorem branch_phase_one (A B b D : ℝ) (z : ℂ) :
    (branchLaplacePhase A B b D z*1).re = (complexReflectionPhase A B b z).im := by
  simp [branchLaplacePhase,mul_re]

private theorem branch_integrable_one {A B b D : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (N : ℕ) {z : ℂ} (hz : 0 < (complexReflectionPhase A B b z).im) :
    IntegrableOn (fun t => branchDensity A B b D N 1 t z) (Ioi 0) :=
  rotatedIntegrand_integrable (reflectionAmplitude_differentiableAt hA hB hb)
    (norm_reflectionAmplitude_le hA hB hb) N (by simp) one_ne_zero
    ((branch_phase_one A B b D z).symm ▸ hz)

private theorem branch_integrable_broken_one {A B b : ℝ} (hB : 0 < B) (hAB : B < A)
    (hb : 0 < b) (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N) (D : ℝ) :
    Integrable (fun p : ℝ×ℝ => branchDensity A B b D N 1 p.2 (shiftedPoint p.1 0))
      ((volume.restrict (Iic (0:ℝ))).prod positiveVolume) ∧
    Integrable (fun p : ℝ×ℝ => branchDensity A B b D N 1 p.2 (shiftedPoint 0 p.1))
      ((volume.restrict (Icc (0:ℝ) (Real.pi/2))).prod positiveVolume) ∧
    Integrable (fun p : ℝ×ℝ => branchDensity A B b D N 1 p.2 (p.1:ℂ))
      ((volume.restrict (Ioi (0:ℝ))).prod positiveVolume) := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let L (v : ℝ) := shiftedPoint v 0
  let M := shiftedPoint 0
  have ap := hB.trans hAB
  have np : 0 < ν := by unfold ν reflectionNu; positivity
  have wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  have cL : Continuous L := by unfold L shiftedPoint; fun_prop
  have cM : Continuous M := by unfold M shiftedPoint; fun_prop
  have rL (v : ℝ) (hv : v ∈ Iic (0:ℝ)) :
      W+2*(1-ν)*|v| ≤ (branchLaplacePhase A B b D (L v)*1).re := by
    rw [branch_phase_one]
    exact shifted_left_im_lower hv
  have rM (v : ℝ) (hv : v ∈ Icc (0:ℝ) (Real.pi/2)) :
      W/2+(W/4)*|v| ≤ (branchLaplacePhase A B b D (M v)*1).re := by
    rw [branch_phase_one,shifted_bridge_im]
    have h : |v| ≤ 2 := by rw [abs_of_nonneg hv.1]; linarith only [hv.2,Real.pi_lt_four]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ W/4)]
  have rR (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      W+2*ν*|v| ≤ (branchLaplacePhase A B b D (v:ℂ)*1).re := by
    rw [branch_phase_one,shifted_right_im,abs_of_pos hv]
  exact ⟨branchContour_integrable ap hB hb hN (by simp) one_ne_zero D cL measurableSet_Iic
      wp (by linarith only [hν]) rL,
    branchContour_integrable ap hB hb hN (by simp) one_ne_zero D cM measurableSet_Icc
      (half_pos wp) (by positivity) rM,
    branchContour_integrable ap hB hb hN (by simp) one_ne_zero D continuous_ofReal measurableSet_Ioi
      wp (by positivity) rR⟩

private theorem contour_one_difference {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (N : ℕ)
    {P : ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ v ∈ S, 0 < (complexReflectionPhase A B b (P v)).im)
    (i₀ : Integrable (fun p : ℝ×ℝ => branchDensity A B b 0 N 1 p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume))
    (i₁ : Integrable (fun p : ℝ×ℝ => branchDensity A B b (reflectionShift A b) N 1 p.2 (P p.1))
      ((volume.restrict S).prod positiveVolume)) :
    scaledContourIntegral A B b N 1 P S =
      branchContourIntegral A B b 0 N 1 P S-
        branchContourIntegral A B b (reflectionShift A b) N 1 P S := by
  unfold scaledContourIntegral branchContourIntegral
  rw [← integral_sub i₀.integral_prod_left i₁.integral_prod_left]
  apply setIntegral_congr_fun hS
  intro v hv
  change (∫ t, scaledReflectionDensity A B b N 1 t (P v) ∂positiveVolume) =
    (∫ t, branchDensity A B b 0 N 1 t (P v) ∂positiveVolume)-
      (∫ t, branchDensity A B b (reflectionShift A b) N 1 t (P v) ∂positiveVolume)
  have j₀ : Integrable (fun t => branchDensity A B b 0 N 1 t (P v)) positiveVolume :=
    branch_integrable_one hA hB hb N (h v hv)
  have j₁ : Integrable (fun t => branchDensity A B b (reflectionShift A b) N 1 t (P v)) positiveVolume :=
    branch_integrable_one hA hB hb N (h v hv)
  rw [← integral_sub j₀ j₁]
  apply integral_congr_ae
  filter_upwards with t
  unfold scaledReflectionDensity branchDensity rotatedIntegrand branchLaplacePhase
  simp only [ofReal_zero,add_zero,mul_one]
  ring

theorem brokenContourMoment_eq_branches {A B b : ℝ} (hB : 0 < B) (hAB : B < A)
    (hb : 0 < b) (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N) :
    brokenContourMoment A B b N 1 =
      brokenBranchMoment A B b 0 N 1-brokenBranchMoment A B b (reflectionShift A b) N 1 := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  have ap := hB.trans hAB
  have np : 0 < ν := by unfold ν reflectionNu; positivity
  have wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  obtain ⟨l₀,m₀,r₀⟩ := branch_integrable_broken_one hB hAB hb hν hN 0
  obtain ⟨l₁,m₁,r₁⟩ := branch_integrable_broken_one hB hAB hb hν hN (reflectionShift A b)
  have L := contour_one_difference ap hB hb N measurableSet_Iic
    (P := fun v => shiftedPoint v 0) (fun v hv => wp.trans_le
      ((le_add_of_nonneg_right (mul_nonneg (by linarith only [hν] : 0 ≤ 2*(1-ν))
        (abs_nonneg v))).trans (shifted_left_im_lower hv))) l₀ l₁
  have M := contour_one_difference ap hB hb N measurableSet_Icc
    (P := shiftedPoint 0) (fun v _ => by rw [shifted_bridge_im]; exact wp) m₀ m₁
  have R := contour_one_difference ap hB hb N measurableSet_Ioi
    (P := Complex.ofReal) (fun v hv => by
      rw [shifted_right_im]
      exact add_pos_of_pos_of_nonneg wp (mul_nonneg (by positivity : 0 ≤ 2*ν) hv.le)) r₀ r₁
  unfold brokenContourMoment brokenBranchMoment
  rw [L,M,R]
  ring

private theorem branch_main_density_eq {A B b t : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (ht : 0 < t) (N : ℕ) (z : ℂ) :
    branchDensity A B b 0 N 1 t (z-((Real.pi/2:ℝ):ℂ)*I) =
      (reflectionRadialWeight A B b N t:ℂ)*
        Complex.exp ((t:ℂ)*schlafliAction (reflectionNu A B b) z) := by
  let C := complexReflectionPhase A B b (z-((Real.pi/2:ℝ):ℂ)*I)
  have e : I*C*(t:ℂ) = ((-reflectionClock A B b*t:ℝ):ℂ)+
      (t:ℂ)*schlafliAction (reflectionNu A B b) z := by
    unfold C
    rw [complexReflectionPhase_shift,← mul_assoc I I,← pow_two,I_sq]
    unfold schlafliAction
    push_cast
    ring
  unfold branchDensity rotatedIntegrand branchLaplacePhase
  simp only [ofReal_zero,add_zero,mul_one,one_mul,neg_mul,neg_neg]
  change (t:ℂ)^N*Complex.exp (I*C*(t:ℂ))*reflectionAmplitude A B b (t:ℂ) = _
  rw [e,Complex.exp_add,reflectionAmplitude_ofReal hA hB hb ht]
  simp only [reflectionRadialWeight,ofReal_mul,ofReal_pow,ofReal_exp]
  ring

theorem brokenMainBranch_im_eq {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N) :
    let F := fun t => reflectionRadialWeight A B b N t*(schlafliContour (reflectionNu A B b) t).im
    IntegrableOn F (Ioi 0) ∧
      (brokenBranchMoment A B b 0 N 1).im = ∫ t in Ioi (0:ℝ), F t := by
  let μ := positiveVolume
  let ν := reflectionNu A B b
  let J := Icc (0:ℝ) (Real.pi/2)
  let F (t : ℝ) (z : ℂ) := branchDensity A B b 0 N 1 t z
  let l (t : ℝ) := ∫ v in Iic (0:ℝ), F t (shiftedPoint v 0)
  let m (t : ℝ) := ∫ v in J, F t (shiftedPoint 0 v)
  let r (t : ℝ) := ∫ v in Ioi (0:ℝ), F t (v:ℂ)
  obtain ⟨xL,xM,xR⟩ := branch_integrable_broken_one hB hAB hb hν hN 0
  have il : Integrable l μ := xL.integral_prod_right
  have im : Integrable m μ := xM.integral_prod_right
  have ir : Integrable r μ := xR.integral_prod_right
  have ilm : Integrable (fun t => l t+m t*I) μ := il.add (im.mul_const I)
  have Fubini : brokenBranchMoment A B b 0 N 1 =
      ∫ t, l t+m t*I+r t ∂μ := by
    have eL : branchContourIntegral A B b 0 N 1 (fun v => shiftedPoint v 0) (Iic 0) =
        ∫ t, l t ∂μ := integral_integral_swap xL
    have eM : branchContourIntegral A B b 0 N 1 (shiftedPoint 0) J =
        ∫ t, m t ∂μ := integral_integral_swap xM
    have eR : branchContourIntegral A B b 0 N 1 Complex.ofReal (Ioi 0) =
        ∫ t, r t ∂μ := integral_integral_swap xR
    unfold brokenBranchMoment
    rw [eL,eM,eR,← integral_mul_const,← integral_add il (im.mul_const I),← integral_add ilm ir]
  let G (t : ℝ) := (reflectionRadialWeight A B b N t:ℂ)*schlafliContour ν t
  have E : (fun t => l t+m t*I+r t) =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    let w := (reflectionRadialWeight A B b N t:ℂ)
    let H (z : ℂ) := Complex.exp ((t:ℂ)*schlafliAction ν z)
    have K (z : ℂ) := branch_main_density_eq (hB.trans hAB) hB hb ht N z
    have eL (v : ℝ) : F t (shiftedPoint v 0) = w*H (v:ℂ) := by
      simpa only [shiftedPoint,ofReal_zero,zero_mul,add_zero] using K (v:ℂ)
    have eM (v : ℝ) : F t (shiftedPoint 0 v) = w*H ((v:ℂ)*I) := by
      simpa only [shiftedPoint,ofReal_zero,zero_add] using K ((v:ℂ)*I)
    have eR (v : ℝ) : F t (v:ℂ) = w*H ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I) := by
      simpa only [add_sub_cancel_right] using K ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)
    change l t+m t*I+r t = G t
    simp only [l,m,r,eL,eM,eR,G,schlafliContour,H,w,J,integral_const_mul]
    ring
  have iG : Integrable G μ := (ilm.add ir).congr E
  have ei : (∫ t, G t ∂μ).im = ∫ t, (G t).im ∂μ := (integral_im (𝕜 := ℂ) iG).symm
  rw [Fubini,integral_congr_ae E,ei]
  have i := iG.im
  change Integrable (fun t => (G t).im) μ at i
  simpa only [IntegrableOn,G,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,ν,μ,positiveVolume] using
    And.intro i (rfl : (∫ t, (G t).im ∂μ) = ∫ t, (G t).im ∂μ)

end GLZ.PositivePhase
