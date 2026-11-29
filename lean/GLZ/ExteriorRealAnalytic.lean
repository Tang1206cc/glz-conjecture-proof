module

public import GLZ.ExteriorRealIntegral
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The exterior integral extends holomorphically in the scale near
every positive real scale where its stationary real part is positive. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set Filter MeasureTheory Metric GLZ.WaveNodes GLZ.PositivePhase GLZ.Binet
open scoped Topology

noncomputable def complexExteriorClock (A B : ℝ) (w : ℂ) : ℂ :=
  w*(((A-B:ℝ):ℂ)*(1-Complex.log w)-((A*Real.log A:ℝ):ℂ)+((B*Real.log B:ℝ):ℂ))-
    ((Real.pi*A:ℝ):ℂ)*I*w

noncomputable def complexExteriorSlope (A B : ℝ) (w : ℂ) : ℂ := ((A+B:ℝ):ℂ)*w

noncomputable def complexExteriorPhase (A B : ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  ((2*Real.cosh u:ℝ):ℂ)+complexExteriorClock A B w+complexExteriorSlope A B w*(u:ℂ)

noncomputable def complexExteriorDensity (A B : ℝ) (N : ℕ) (w : ℂ) (p : ℝ×ℝ) : ℂ :=
  (p.2:ℂ)^N*scaleStirling A B (w*(p.2:ℂ))*
    Complex.exp (-(p.2:ℂ)*complexExteriorPhase A B w p.1)

noncomputable def complexExteriorMoment (A B : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  ∫ p, complexExteriorDensity A B N w p ∂(volume.restrict (univ : Set ℝ)).prod positiveVolume

private theorem complexExteriorClock_diff (A B : ℝ) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (complexExteriorClock A B) w := by
  have L : DifferentiableAt ℂ Complex.log w := Complex.differentiableAt_log (mem_slitPlane_iff.mpr (Or.inl hw))
  unfold complexExteriorClock
  fun_prop

private theorem complexExteriorPhase_diff (A B u : ℝ) {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (fun w => complexExteriorPhase A B w u) w := by
  have C := complexExteriorClock_diff A B hw
  unfold complexExteriorPhase complexExteriorSlope
  fun_prop

private theorem complexExteriorPhase_ofReal (A B : ℝ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    complexExteriorPhase A B (b:ℂ) u =
      (realReflectionPhase A B b u:ℂ)-((Real.pi*A*b:ℝ):ℂ)*I := by
  unfold complexExteriorPhase complexExteriorClock complexExteriorSlope realReflectionPhase
    reflectionClock reflectionNu
  rw [← Complex.ofReal_log hb.le]
  push_cast
  ring

private theorem complexExteriorPhase_re_ofReal (A B : ℝ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (complexExteriorPhase A B (b:ℂ) u).re = realReflectionPhase A B b u := by
  rw [complexExteriorPhase_ofReal A B hb]
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero]

theorem complexExteriorMoment_ofReal (A B : ℝ) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    complexExteriorMoment A B N (b:ℂ) = realExteriorMoment A B b N := by
  unfold complexExteriorMoment realExteriorMoment
  rw [Measure.restrict_univ,← integral_prod_swap (fun p : ℝ×ℝ => realExteriorDensity A B b N p.1 p.2)]
  congr 1
  funext p
  unfold complexExteriorDensity realExteriorDensity reflectionAmplitude
  rw [complexExteriorPhase_ofReal A B hb]
  rfl

private theorem complexExterior_nearby_damping {A B b : ℝ} (hb : 0 < b)
    (h : 0 < (realExteriorRate A B b).re) :
    ∃ W δ ε : ℝ, 0 < W ∧ 0 < δ ∧ 0 < ε ∧
      ∀ w ∈ ball (b:ℂ) ε, 0 < w.re ∧ ∀ u : ℝ, W+δ*|u| ≤ (complexExteriorPhase A B w u).re := by
  let D := complexExteriorClock A B
  let E := complexExteriorSlope A B
  let W := (realExteriorRate A B b).re/4
  obtain ⟨δ,δp,F⟩ := realExterior_phase_damping h
  have b' : 0 < (b:ℂ).re := by simpa only [ofReal_re] using hb
  have d : ContinuousAt (fun w => (D w).re) (b:ℂ) :=
    continuous_re.continuousAt.comp (complexExteriorClock_diff A B b').continuousAt
  have e : ContinuousAt (fun w => (E w).re) (b:ℂ) := by unfold E complexExteriorSlope; fun_prop
  have Wp : 0 < W := by unfold W; positivity
  have c₀ : ∀ᶠ w in 𝓝 (b:ℂ), 0 < w.re :=
    continuousAt_const.eventually_lt continuous_re.continuousAt b'
  have c₁ : ∀ᶠ w in 𝓝 (b:ℂ), |(D w).re-(D (b:ℂ)).re| < W := by
    simpa only [Real.dist_eq] using d.eventually (ball_mem_nhds _ Wp)
  have c₂ : ∀ᶠ w in 𝓝 (b:ℂ), |(E w).re-(E (b:ℂ)).re| < δ/2 := by
    simpa only [Real.dist_eq] using e.eventually (ball_mem_nhds _ (half_pos δp))
  obtain ⟨ε,εp,K⟩ := Metric.mem_nhds_iff.mp (c₀.and (c₁.and c₂))
  refine ⟨W,δ/2,ε,Wp,half_pos δp,εp,?_⟩
  intro w hw
  obtain ⟨P,J,L⟩ := K hw
  refine ⟨P,fun u => ?_⟩
  have F' := F u
  rw [← complexExteriorPhase_re_ofReal A B hb u] at F'
  have Δ : -((δ/2)*|u|) ≤ ((E w).re-(E (b:ℂ)).re)*u := by
    have v := neg_abs_le (((E w).re-(E (b:ℂ)).re)*u)
    rw [abs_mul] at v
    linarith only [v,mul_le_mul_of_nonneg_right L.le (abs_nonneg u)]
  simp only [complexExteriorPhase,add_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero] at F' ⊢
  change _ ≤ 2*Real.cosh u+(D w).re+(E w).re*u
  change _ ≤ 2*Real.cosh u+(D (b:ℂ)).re+(E (b:ℂ)).re*u at F'
  unfold W at J ⊢
  linarith only [F',Δ,(abs_lt.mp J).1]

theorem complexExteriorMoment_analyticAt {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (h : 0 < (realExteriorRate A B b).re) :
    AnalyticAt ℂ (complexExteriorMoment A B N) (b:ℂ) := by
  let μ := (volume.restrict (univ : Set ℝ)).prod positiveVolume
  let M := Real.exp (|Real.log A-Real.log B|/2)
  let F := complexExteriorDensity A B N
  obtain ⟨W,δ,ε,Wp,δp,εp,P⟩ := complexExterior_nearby_damping hb h
  let V := ball (b:ℂ) (ε/2)
  have qpos : ∀ᵐ p ∂μ, 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have mF (w : ℂ) (hw : w ∈ ball (b:ℂ) ε) : AEStronglyMeasurable (F w) μ := by
    have K : ContinuousOn (fun q : ℝ => scaleStirling A B (w*(q:ℂ))) (Ioi 0) := by
      intro q (hq : 0 < q)
      have p : 0 < (w*(q:ℂ)).re := by
        simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos (P w hw).1 hq
      have d := differentiableAt_scaleStirling hA hB p.le (fun e => p.ne' (by rw [e,zero_re]))
      apply ContinuousAt.continuousWithinAt
      exact ContinuousAt.comp (f := fun u : ℝ => w*(u:ℂ)) d.continuousAt (by fun_prop)
    have G : AEStronglyMeasurable (fun p : ℝ×ℝ => scaleStirling A B (w*(p.2:ℂ))) μ :=
      (K.aestronglyMeasurable measurableSet_Ioi).comp_snd
    have Q : Continuous (fun p : ℝ×ℝ => (p.2:ℂ)^N) := by fun_prop
    have R : Continuous (fun p : ℝ×ℝ => Complex.exp (-(p.2:ℂ)*complexExteriorPhase A B w p.1)) := by
      unfold complexExteriorPhase
      fun_prop
    exact (Q.aestronglyMeasurable.mul G).mul R.aestronglyMeasurable
  have dF {p : ℝ×ℝ} (hp : 0 < p.2) {w : ℂ} (hw : w ∈ ball (b:ℂ) ε) :
      DifferentiableAt ℂ (fun w => F w p) w := by
    have wp := (P w hw).1
    have R : 0 < (w*(p.2:ℂ)).re := by
      simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos wp hp
    have D := differentiableAt_scaleStirling hA hB R.le (fun e => R.ne' (by rw [e,zero_re]))
    have C := complexExteriorPhase_diff A B p.1 wp
    have D' := D.comp w (differentiableAt_id.mul_const (p.2:ℂ))
    exact ((D'.const_mul _).mul ((C.const_mul _).cexp))
  have bF {p : ℝ×ℝ} (hp : 0 < p.2) {w : ℂ} (hw : w ∈ ball (b:ℂ) ε) :
      ‖F w p‖ ≤ gammaLinearMajorant N W δ M p := by
    have R : 0 < (w*(p.2:ℂ)).re := by
      simpa only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos (P w hw).1 hp
    have J := norm_scaleStirling_le hA hB R.le (fun e => R.ne' (by rw [e,zero_re]))
    have X : ‖Complex.exp (-(p.2:ℂ)*complexExteriorPhase A B w p.1)‖ ≤
        Real.exp (-(W+δ*|p.1|)*p.2) := by
      rw [norm_exp,Real.exp_le_exp]
      simp only [neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_right ((P w hw).2 p.1) hp.le]
    unfold F complexExteriorDensity
    rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hp.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left J (pow_nonneg hp.le N)) X (norm_nonneg _)
      (by positivity)).trans ?_
    rw [show p.2^N*M*Real.exp (-(W+δ*|p.1|)*p.2) = M*(p.2^N*Real.exp (-(W+δ*|p.1|)*p.2)) by ring]
    exact gammaLinearMajorant_le hN Wp δp (Real.exp_pos _).le hp
  have H : DifferentiableOn ℂ (complexExteriorMoment A B N) V := by
    intro w hw
    have J : ball w (2*(ε/4)) ⊆ ball (b:ℂ) ε := by
      intro u hu
      have a := mem_ball.mp hu
      have c := mem_ball.mp hw
      exact mem_ball.mpr ((dist_triangle u w (b:ℂ)).trans_lt (by linarith only [a,c]))
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_integral_of_dominated_holomorphic (μ := μ) (F := F)
      (δ := ε/4) (by positivity) (fun u hu => mF u (J hu))
    · filter_upwards [qpos] with p hp u hu
      exact (dF hp (J hu)).differentiableWithinAt
    · filter_upwards [qpos] with p hp u hu
      exact bF hp (J hu)
    · exact gammaLinearMajorant_integrable N Wp δ M univ
  exact H.analyticOnNhd isOpen_ball _ (mem_ball_self (half_pos εp))

end GLZ.ExteriorGamma
