module

public import GLZ.PositiveReflectionBound
import Mathlib.Analysis.Real.Pi.Bounds

/-! Absolute convergence allows the three tilted contour bounds to be
averaged over the radial variable. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.ExteriorGamma

noncomputable def reflectedMomentMajorant (A B b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  tiltRadialMajorant A B b N t*(3+3/t+1/(2*reflectionNu A B b*t))

theorem norm_reflectedBranch_le_radial {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hν : reflectionNu A B b < 1) {N : ℕ} (hN : 2 ≤ N)
    (iM : IntegrableOn (reflectedMomentMajorant A B b N) (Ioi 0)) :
    ‖brokenBranchMoment A B b (reflectionShift A b) N 1‖ ≤
      (Real.sqrt 2)^(N+1)*(∫ t in Ioi (0:ℝ), reflectedMomentMajorant A B b N t) := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let D := reflectionShift A b
  let s : ℂ := 1+I
  let L (v : ℝ) := shiftedPoint v 0
  let M := shiftedPoint 0
  let J := Icc (0:ℝ) (Real.pi/2)
  let F (t : ℝ) (z : ℂ) := branchDensity A B b D N s t z
  have ap := hB.trans hAB
  have np : 0 < ν := by unfold ν reflectionNu; positivity
  have wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  have sn : 0 < s.re := by simp [s]
  have nz : s ≠ 0 := fun e => sn.ne' (by rw [e,zero_re])
  have cL : Continuous L := by unfold L shiftedPoint; fun_prop
  have cM : Continuous M := by unfold M shiftedPoint; fun_prop
  have rL (v : ℝ) (hv : v ∈ Iic (0:ℝ)) :
      W+2*(1-ν)*|v| ≤ (branchLaplacePhase A B b D (L v)*s).re := by
    have h := tilted_reflected_phase_ge hb.le hAB.le np.le (v := v) (δ := 0)
      ⟨le_rfl,Real.pi_div_two_pos.le⟩
    exact (shifted_left_im_lower hv).trans ((le_add_of_nonneg_left (by positivity : 0 ≤ Real.pi*ν)).trans h)
  have rM (v : ℝ) (hv : v ∈ J) :
      W/2+(W/4)*|v| ≤ (branchLaplacePhase A B b D (M v)*s).re := by
    have H : |v| ≤ 2 := by
      rw [abs_of_nonneg hv.1]
      linarith only [hv.2,Real.pi_lt_four]
    have e := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ W/4)
    have R := reflectedBridgeRate hAB.le hb.le np.le hv
    unfold reflectionTiltRate at R
    change _ ≤ _ at R
    linarith only [e,R,mul_nonneg Real.pi_pos.le np.le]
  have rR (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) :
      W+2*ν*|v| ≤ (branchLaplacePhase A B b D (v:ℂ)*s).re := by
    rw [abs_of_pos hv]
    have q := reflectedRightRate hAB.le hb.le np.le (v := v)
    unfold reflectionTiltRate at q
    linarith only [q,mul_nonneg Real.pi_pos.le np.le]
  have xL := branchContour_integrable ap hB hb hN sn.le nz D cL measurableSet_Iic wp
    (by linarith only [hν] : 0 < 2*(1-ν)) rL
  have xM := branchContour_integrable ap hB hb hN sn.le nz D cM measurableSet_Icc (half_pos wp)
    (by positivity : 0 < W/4) rM
  have xR := branchContour_integrable ap hB hb hN sn.le nz D continuous_ofReal measurableSet_Ioi wp
    (by positivity : 0 < 2*ν) rR
  let l (t : ℝ) := ∫ v in Iic (0:ℝ), F t (L v)
  let m (t : ℝ) := ∫ v in J, F t (M v)
  let r (t : ℝ) := ∫ v in Ioi (0:ℝ), F t (v:ℂ)
  have iL : Integrable l positiveVolume := xL.integral_prod_right
  have iJ : Integrable m positiveVolume := xM.integral_prod_right
  have iR : Integrable r positiveVolume := xR.integral_prod_right
  have eL : branchContourIntegral A B b D N s L (Iic 0) = ∫ t, l t ∂positiveVolume :=
    integral_integral_swap xL
  have eM : branchContourIntegral A B b D N s M J = ∫ t, m t ∂positiveVolume :=
    integral_integral_swap xM
  have eR : branchContourIntegral A B b D N s Complex.ofReal (Ioi 0) = ∫ t, r t ∂positiveVolume :=
    integral_integral_swap xR
  have E : brokenBranchMoment A B b D N s = ∫ t, l t+m t*I+r t ∂positiveVolume := by
    change branchContourIntegral A B b D N s L (Iic 0)+branchContourIntegral A B b D N s M J*I+
      branchContourIntegral A B b D N s Complex.ofReal (Ioi 0) = _
    rw [eL,eM,eR]
    have iLM : Integrable (fun t => l t+m t*I) positiveVolume := iL.add (iJ.mul_const I)
    rw [← integral_mul_const,← integral_add iL (iJ.mul_const I),← integral_add iLM iR]
  have A : ‖∫ t, l t+m t*I+r t ∂positiveVolume‖ ≤
      ∫ t in Ioi (0:ℝ), reflectedMomentMajorant A B b N t := by
    apply norm_integral_le_of_norm_le iM
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
    let q := tiltRadialMajorant A B b N t
    have H : ‖l t‖ ≤ q*(1+3/t) :=
      norm_reflected_left_integral hB hAB hb ⟨np.le,hν.le⟩ N ht
    have J₀ := norm_reflected_bridge_integral hB hAB hb np.le N ht
    have J' : ‖m t*I‖ ≤ q*2 := by
      rw [norm_mul,norm_I,mul_one]
      exact J₀
    have R : ‖r t‖ ≤ q*(1/(2*ν*t)) :=
      norm_reflected_right_integral hB hAB hb np N ht
    calc
      _ ≤ (‖l t‖+‖m t*I‖)+‖r t‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (q*(1+3/t)+q*2)+q*(1/(2*ν*t)) := add_le_add (add_le_add H J') R
      _ = _ := by
        unfold reflectedMomentMajorant q ν
        simp only [div_eq_mul_inv]
        ring
  have S : ‖s‖ = Real.sqrt 2 := by
    rw [Complex.norm_def,Complex.normSq_apply]
    norm_num [s,add_re,add_im]
  rw [broken_reflected_branch_tilt hB hAB hb hν N,show 1+I = s from rfl,E,norm_mul,norm_pow,S]
  exact mul_le_mul_of_nonneg_left A (pow_nonneg (Real.sqrt_nonneg 2) _)

end GLZ.PositivePhase
