module

public import GLZ.PositiveBrokenContour
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Extending the scale parameter to complex values preserves the
strict damping on the three fixed contour segments in an open domain. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter
open scoped Topology

noncomputable def complexNu (A B : ℝ) (b : ℂ) : ℂ := b*((A+B:ℝ):ℂ)/2

noncomputable def complexClock (A B : ℝ) (b : ℂ) : ℂ :=
  b*(((A-B:ℝ):ℂ)*(1-Complex.log b)-(A*Real.log A:ℝ)+(B*Real.log B:ℝ))

noncomputable def complexShift (A : ℝ) (b : ℂ) : ℂ := ((2*Real.pi*A:ℝ):ℂ)*b

noncomputable def reflectionPhaseAtParameter (A B : ℝ) (b z : ℂ) : ℂ :=
  2*Complex.cosh z-(Real.pi:ℂ)*complexNu A B b+
    I*(complexClock A B b+2*complexNu A B b*z)

theorem complexNu_real (A B b : ℝ) : complexNu A B (b:ℂ) = (reflectionNu A B b:ℂ) := by
  unfold complexNu reflectionNu
  push_cast
  rfl

theorem complexClock_real (A B : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    complexClock A B (b:ℂ) = (reflectionClock A B b:ℂ) := by
  unfold complexClock reflectionClock
  rw [← Complex.ofReal_log hb]
  push_cast
  rfl

theorem complexShift_real (A b : ℝ) : complexShift A (b:ℂ) = (reflectionShift A b:ℂ) := by
  unfold complexShift reflectionShift
  push_cast
  rfl

theorem reflectionPhaseAtParameter_real (A B : ℝ) {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    reflectionPhaseAtParameter A B (b:ℂ) z = complexReflectionPhase A B b z := by
  unfold reflectionPhaseAtParameter complexReflectionPhase
  rw [complexNu_real,complexClock_real A B hb,ofReal_mul]

theorem reflectionPhaseAtParameter_shifted_im (A B : ℝ) (b : ℂ) (v δ : ℝ) :
    (reflectionPhaseAtParameter A B b (shiftedPoint v δ)).im =
      (complexClock A B b).re+2*(complexNu A B b).re*v-2*(complexNu A B b).im*δ-
        2*Real.sinh v*Real.cos δ := by
  let z := (v:ℂ)+(δ:ℂ)*I
  have H : Complex.cosh (z-((Real.pi/2:ℝ):ℂ)*I) = -I*Complex.sinh z := by
    rw [Complex.cosh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cos,
      ← Complex.ofReal_sin,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp only [ofReal_zero,ofReal_one,mul_zero,one_mul,zero_sub]
    ring
  have E : reflectionPhaseAtParameter A B b (shiftedPoint v δ) =
      I*(complexClock A B b+2*complexNu A B b*z-2*Complex.sinh z) := by
    unfold reflectionPhaseAtParameter
    rw [show shiftedPoint v δ = z-((Real.pi/2:ℝ):ℂ)*I from rfl,H,ofReal_div,ofReal_ofNat]
    ring_nf
    rw [I_sq]
    ring
  rw [E]
  unfold z
  rw [Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← ofReal_sinh,← ofReal_cosh,
    ← ofReal_sin,← ofReal_cos]
  simp only [add_re,add_im,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
    mul_one,one_mul,zero_add,add_zero,sub_zero]
  norm_num
  ring

noncomputable def contourDampingWidth (A B : ℝ) (b : ℂ) : ℝ :=
  (complexClock A B b).re-Real.pi*|(complexNu A B b).im|-|(complexShift A b).im|

def positiveContourDomain (A B : ℝ) : Set ℂ :=
  {b | 0 < b.re ∧ 0 < (complexNu A B b).re ∧ (complexNu A B b).re < 1 ∧ 0 < contourDampingWidth A B b}

theorem differentiableAt_complexClock (A B : ℝ) {b : ℂ} (hb : 0 < b.re) :
    DifferentiableAt ℂ (complexClock A B) b := by
  have L := (Complex.hasStrictDerivAt_log (mem_slitPlane_iff.mpr (Or.inl hb))).hasDerivAt.differentiableAt
  unfold complexClock
  exact differentiableAt_id.mul
    ((((L.const_sub (1:ℂ)).const_mul _).sub_const _).add_const _)

theorem differentiableAt_reflectionPhaseAtParameter (A B : ℝ) (z : ℂ) {b : ℂ} (hb : 0 < b.re) :
    DifferentiableAt ℂ (fun v => reflectionPhaseAtParameter A B v z) b := by
  have dW := differentiableAt_complexClock A B hb
  have dν : DifferentiableAt ℂ (complexNu A B) b := by unfold complexNu; fun_prop
  unfold reflectionPhaseAtParameter
  fun_prop

theorem continuous_complexNu (A B : ℝ) : Continuous (complexNu A B) := by unfold complexNu; fun_prop

theorem continuousAt_contourDampingWidth (A B : ℝ) {b : ℂ} (hb : 0 < b.re) :
    ContinuousAt (contourDampingWidth A B) b := by
  have L : ContinuousAt (fun v : ℂ => (complexClock A B v).re) b :=
    continuous_re.continuousAt.comp (differentiableAt_complexClock A B hb).continuousAt
  have cS : Continuous (complexShift A) := by unfold complexShift; fun_prop
  exact (L.sub ((continuous_im.comp (continuous_complexNu A B)).abs.continuousAt.const_mul _)).sub
    (continuous_im.comp cS).abs.continuousAt

theorem isOpen_positiveContourDomain (A B : ℝ) : IsOpen (positiveContourDomain A B) := by
  rw [isOpen_iff_mem_nhds]
  intro b (hb : _ ∧ _ ∧ _ ∧ _)
  have cν := continuous_complexNu A B
  have cD := continuousAt_contourDampingWidth A B hb.1
  have A₀ := continuous_re.continuousAt.tendsto.eventually (eventually_gt_nhds hb.1)
  have B₀ := (continuous_re.comp cν).continuousAt.tendsto.eventually (eventually_gt_nhds hb.2.1)
  have C₀ := (continuous_re.comp cν).continuousAt.tendsto.eventually (eventually_lt_nhds hb.2.2.1)
  have D₀ := cD.tendsto.eventually (eventually_gt_nhds hb.2.2.2)
  filter_upwards [A₀,B₀,C₀,D₀] with z a b c d
  exact ⟨a,b,c,d⟩

theorem ofReal_mem_positiveContourDomain {A B b : ℝ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b) (hn : reflectionNu A B b < 1) :
    (b:ℂ) ∈ positiveContourDomain A B := by
  have Ap := hB.trans hAB
  have Np : 0 < reflectionNu A B b := by unfold reflectionNu; positivity
  have Wp := reflectionClock_pos hB hAB hb hn.le
  unfold positiveContourDomain contourDampingWidth
  simp only [mem_ofPred_eq,complexNu_real,complexShift_real,complexClock_real A B hb.le,
    ofReal_im,ofReal_re,abs_zero,mul_zero,sub_zero]
  exact ⟨hb,Np,hn,Wp⟩

private theorem contourDampingWidth_le {A B : ℝ} {b η : ℂ} {δ : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) (hη : |η.im| ≤ |(complexShift A b).im|) :
    contourDampingWidth A B b ≤
      (complexClock A B b).re-2*(complexNu A B b).im*δ+η.im := by
  have c : 2*(complexNu A B b).im*δ ≤ Real.pi*|(complexNu A B b).im| := calc
    _ ≤ 2*|(complexNu A B b).im| * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) hδ.1
    _ = (2*δ)*|(complexNu A B b).im| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hδ.2]) (abs_nonneg _)
  unfold contourDampingWidth
  linarith only [c,hη,neg_le_abs η.im]

theorem complex_left_damping {A B : ℝ} {b η : ℂ} {v : ℝ} (hv : v ≤ 0)
    (hη : |η.im| ≤ |(complexShift A b).im|) :
    contourDampingWidth A B b+2*(1-(complexNu A B b).re)*|v| ≤
      (reflectionPhaseAtParameter A B b (shiftedPoint v 0)+η).im := by
  have h := contourDampingWidth_le (B := B) (δ := 0) ⟨le_rfl,Real.pi_div_two_pos.le⟩ hη
  simp only [mul_zero,sub_zero] at h
  have s := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hv)
  rw [Real.sinh_neg] at s
  rw [add_im,reflectionPhaseAtParameter_shifted_im,Real.cos_zero,mul_one,mul_zero,sub_zero,abs_of_nonpos hv]
  linarith only [h,s]

theorem complex_right_damping {A B : ℝ} {b η : ℂ} {v : ℝ} (hv : 0 ≤ v)
    (hη : |η.im| ≤ |(complexShift A b).im|) :
    contourDampingWidth A B b+2*(complexNu A B b).re*|v| ≤
      (reflectionPhaseAtParameter A B b (v:ℂ)+η).im := by
  have h := contourDampingWidth_le (B := B) (δ := Real.pi/2) ⟨Real.pi_div_two_pos.le,le_rfl⟩ hη
  rw [← shiftedPoint_real v,add_im,reflectionPhaseAtParameter_shifted_im,
    Real.cos_pi_div_two,mul_zero,sub_zero,abs_of_nonneg hv]
  linarith only [h]

theorem complex_bridge_damping {A B : ℝ} {b η : ℂ} {δ : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) (Real.pi/2)) (hη : |η.im| ≤ |(complexShift A b).im|) :
    contourDampingWidth A B b ≤ (reflectionPhaseAtParameter A B b (shiftedPoint 0 δ)+η).im := by
  have h := contourDampingWidth_le (B := B) hδ hη
  rw [add_im,reflectionPhaseAtParameter_shifted_im]
  simpa only [mul_zero,Real.sinh_zero,zero_mul,add_zero,sub_zero] using h

end GLZ.PositivePhase
