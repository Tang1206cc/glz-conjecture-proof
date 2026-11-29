module

public import GLZ.PositivePhase

/-! The actual argument of the complex saddle action decreases continuously
from π/2 to 0 as the physical point moves out from the turning point. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set

noncomputable def realPart (b : ℝ) := 2*(Real.sin b-b*Real.cos b)

private theorem cospos {b : ℝ} (h : b ∈ Ico (0:ℝ) (Real.pi/2)) : 0 < Real.cos b :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1,Real.pi_pos],h.2⟩

private theorem sinpos {b : ℝ} (h : b ∈ Ioo (0:ℝ) (Real.pi/2)) : 0 < Real.sin b :=
  Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,Real.pi_pos])

theorem realPart_pos {b : ℝ} (h : b ∈ Ioo (0:ℝ) (Real.pi/2)) : 0 < realPart b := by
  have t := Real.lt_tan h.1 h.2
  rw [Real.tan_eq_sin_div_cos,lt_div_iff₀ (cospos ⟨h.1.le,h.2⟩)] at t
  unfold realPart
  linarith

theorem realPart_deriv (b : ℝ) : HasDerivAt realPart (2*b*Real.sin b) b := by
  have H := ((Real.hasDerivAt_sin b).sub ((hasDerivAt_id b).mul (Real.hasDerivAt_cos b))).const_mul 2
  change HasDerivAt realPart _ b at H
  convert H using 1
  dsimp only [id_eq]
  ring

private noncomputable def correction (b : ℝ) := b*Real.cos b-Real.sin b-Real.log (Real.cos b)*Real.sin b

private theorem correction_deriv {b : ℝ} (hp : 0 < Real.cos b) : HasDerivAt correction
    (Real.sin b*(Real.tan b-b)+(-Real.log (Real.cos b))*Real.cos b) b := by
  have H := (((hasDerivAt_id b).mul (Real.hasDerivAt_cos b)).sub (Real.hasDerivAt_sin b)).sub
    (((Real.hasDerivAt_log hp.ne').comp b (Real.hasDerivAt_cos b)).mul (Real.hasDerivAt_sin b))
  change HasDerivAt correction _ b at H
  convert H using 1
  simp only [Real.tan_eq_sin_div_cos,id_eq,Function.comp_apply]
  field_simp [hp.ne']
  ring

private theorem correction_nonneg {b : ℝ} (hb : b ∈ Ico (0:ℝ) (Real.pi/2)) : 0 ≤ correction b := by
  have mono : MonotoneOn correction (Ico (0:ℝ) (Real.pi/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico ..)
    · exact fun t ht => (correction_deriv (cospos ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (correction_deriv (cospos ⟨ht.1.le,ht.2⟩)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have hp := cospos ⟨ht.1.le,ht.2⟩
      rw [(correction_deriv hp).deriv]
      exact add_nonneg (mul_nonneg (sinpos ht).le (sub_nonneg.mpr (Real.le_tan ht.1.le ht.2)))
        (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.le (Real.cos_le_one t))) hp.le)
  have m := mono (show (0:ℝ) ∈ Ico 0 (Real.pi/2) from ⟨le_rfl,Real.pi_div_two_pos⟩) hb hb.1
  simpa [correction] using m

private theorem ratio_decreases {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    StrictAntiOn (fun b => width A s (Real.cos b)/realPart b) (Ioo (0:ℝ) (Real.pi/2)) := by
  have continuousR : Continuous realPart := by unfold realPart; fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
  · exact ((continuous_width A s).comp Real.continuous_cos).continuousOn.div continuousR.continuousOn
      (fun b hb => (realPart_pos hb).ne')
  intro b hb
  rw [interior_Ioo] at hb
  have hp := cospos ⟨hb.1.le,hb.2⟩
  have H := ((width_deriv A s hp).comp b (Real.hasDerivAt_cos b)).div (realPart_deriv b) (realPart_pos hb).ne'
  change deriv ((width A s ∘ Real.cos) / realPart) b < 0
  rw [H.deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (realPart_pos hb))
  have key : (A-2*s*(Real.log (Real.cos b)+1))*(-Real.sin b)*realPart b -
        width A s (Real.cos b)*(2*b*Real.sin b) =
      -2*Real.sin b*(A*Real.sin b+2*s*correction b) := by unfold realPart width correction; ring
  change (A-2*s*(Real.log (Real.cos b)+1))*(-Real.sin b)*realPart b -
        width A s (Real.cos b)*(2*b*Real.sin b) < 0
  rw [key]
  have hG := correction_nonneg ⟨hb.1.le,hb.2⟩
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sinpos hb))
    (add_pos_of_pos_of_nonneg (mul_pos hA (sinpos hb)) (mul_nonneg (by linarith) hG))

noncomputable def action (A s b : ℝ) : ℂ :=
  (realPart b:ℂ)+(width A s (Real.cos b):ℂ)*Complex.I

noncomputable def phase (A s b : ℝ) := (action A s b).arg

private theorem components (A s b : ℝ) :
    (action A s b).re = realPart b ∧ (action A s b).im = width A s (Real.cos b) := by simp [action]

theorem phase_continuousOn {A s : ℝ} (hA : 0 < A) :
    ContinuousOn (phase A s) (Icc (0:ℝ) (Real.pi/2)) := by
  have ct : Continuous (action A s) := by
    unfold action
    apply Continuous.add
    · exact Complex.continuous_ofReal.comp (by unfold realPart; fun_prop)
    · exact (Complex.continuous_ofReal.comp ((continuous_width A s).comp Real.continuous_cos)).mul continuous_const
  intro b hb
  apply (Complex.continuousAt_arg ?_).comp_continuousWithinAt ct.continuousWithinAt
  rw [Complex.mem_slitPlane_iff,(components ..).1,(components ..).2]
  rcases eq_or_lt_of_le hb.1 with e | bp
  · right
    simp [← e,width,hA.ne']
  rcases eq_or_lt_of_le hb.2 with e | bl
  · left
    simp [e,realPart]
  exact Or.inl (realPart_pos ⟨bp,bl⟩)

theorem phase_at_turn {A s : ℝ} (hA : 0 < A) : phase A s 0 = Real.pi/2 := by
  apply Complex.arg_eq_pi_div_two_iff.mpr
  simp [action,realPart,width,hA]

theorem phase_at_infinity (A s : ℝ) : phase A s (Real.pi/2) = 0 := by
  simp [phase,action,realPart,width]

theorem phase_decreases {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s) :
    StrictAntiOn (phase A s) (Ioo (0:ℝ) (Real.pi/2)) := by
  have rep {b : ℝ} (hb : b ∈ Ioo (0:ℝ) (Real.pi/2)) :
      phase A s b = Real.arctan (width A s (Real.cos b) / realPart b) := by
    have hn := width_pos hA hs ⟨cospos ⟨hb.1.le,hb.2⟩,Real.cos_le_one b⟩
    have bound := Complex.arg_nonneg_iff.mpr ((components A s b).2 ▸ hn.le)
    have pos := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ((components A s b).1 ▸ realPart_pos hb))
    rw [← (components A s b).1,← (components A s b).2,← Complex.tan_arg,Real.arctan_tan (by linarith [Real.pi_pos]) pos]
    rfl
  intro a ha b hb hab
  rw [rep ha,rep hb]
  exact Real.arctan_strictMono (ratio_decreases hA hs ha hb hab)

theorem phase_unique {A s θ : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ∃! b : ℝ, b ∈ Ioo (0:ℝ) (Real.pi/2) ∧ phase A s b = θ := by
  have h : -θ ∈ Ioo (-(phase A s 0)) (-(phase A s (Real.pi/2))) := by
    rw [phase_at_turn hA,phase_at_infinity]
    constructor <;> linarith [hθ.1,hθ.2]
  obtain ⟨b,hb,he⟩ := intermediate_value_Ioo Real.pi_div_two_pos.le (phase_continuousOn hA).neg h
  have eq : phase A s b = θ := neg_injective he
  exact ⟨b,⟨hb,eq⟩,fun y hy => (phase_decreases hA hs).injOn hy.1 hb (hy.2.trans eq.symm)⟩

end GLZ.PositivePhase
