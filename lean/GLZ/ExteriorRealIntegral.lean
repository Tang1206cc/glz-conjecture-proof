module

public import GLZ.ExteriorRealMoment
public import GLZ.GammaLinearDamping
import Mathlib.MeasureTheory.Integral.Prod

/-! Centering the exterior real Gamma phase leaves the same Barnes
action in both branches. A positive stationary value controls Fubini. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set MeasureTheory Filter GLZ.WaveNodes GLZ.PositivePhase

noncomputable def realExteriorRate (A B b : ℝ) : ℂ :=
  (realReflectionPhase A B b (-barnesCenter ((A+B)*b) 1):ℂ)-((Real.pi*A*b:ℝ):ℂ)*I

theorem realExteriorRate_re (A B b : ℝ) :
    (realExteriorRate A B b).re =
      realReflectionPhase A B b (-barnesCenter ((A+B)*b) 1) := by
  simp only [realExteriorRate,sub_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero]

theorem realExteriorPhase_centered (A B b u : ℝ) :
    let K := (A+B)*b
    let s := barnesCenter K 1
    realReflectionPhase A B b (-(s+u)) = (realExteriorRate A B b).re+barnesAction K 1 u := by
  let K := (A+B)*b
  let s := barnesCenter K 1
  have e := realReflectionPhase_eq_stationary A B b 0
  have f : barnesAction K 1 0 = 0 := by simp [barnesAction]
  change realReflectionPhase A B b (-(s+0)) =
    barnesCurvature K 1-K*s+reflectionClock A B b+barnesAction K 1 0 at e
  rw [f,add_zero,add_zero] at e
  rw [realExteriorRate_re,e]
  exact realReflectionPhase_eq_stationary A B b u

theorem realExterior_phase_damping {A B b : ℝ} (h : 0 < (realExteriorRate A B b).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, (realExteriorRate A B b).re/2+δ*|u| ≤ realReflectionPhase A B b u := by
  let K := (A+B)*b
  let s := barnesCenter K 1
  let W := (realExteriorRate A B b).re
  let δ := min 1 (W/(2*(1+|s|)))
  have s₀ : 0 < 1+|s| := by positivity
  have p : 0 < δ := lt_min one_pos (div_pos h (by positivity))
  have δ₁ : δ ≤ 1 := min_le_left _ _
  have D : δ*(1+|s|) ≤ W/2 := by
    have F := (le_div_iff₀ (show 0 < 2*(1+|s|) by positivity)).mp
      (min_le_right (1:ℝ) (W/(2*(1+|s|))))
    change δ*(2*(1+|s|)) ≤ W at F
    linarith only [F]
  refine ⟨δ,p,?_⟩
  intro u
  let x := -u-s
  have e : -(s+x) = u := by unfold x; ring
  have R := realExteriorPhase_centered A B b x
  change realReflectionPhase A B b (-(s+x)) = W+barnesAction K 1 x at R
  rw [e] at R
  have a : |u| ≤ |x|+|s| := by
    have q := abs_add_le x s
    rw [show x+s = -u by unfold x; ring,abs_neg] at q
    exact q
  have C : |x| ≤ x^2+1 := by nlinarith only [sq_nonneg (|x|-1/2),sq_abs x]
  have F : x^2 ≤ barnesAction K 1 x := by
    simpa only [one_mul] using barnesAction_lower K (Y := 1) one_pos x
  have a' := mul_le_mul_of_nonneg_left a p.le
  have C' := mul_le_mul_of_nonneg_left C p.le
  have L := mul_le_mul_of_nonneg_right δ₁ (sq_nonneg x)
  nlinarith only [R,D,F,a',C',L]

theorem realExteriorDensity_integrable {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (h : 0 < (realExteriorRate A B b).re) :
    Integrable (fun p : ℝ×ℝ => realExteriorDensity A B b N p.1 p.2) (positiveVolume.prod volume) := by
  let W := (realExteriorRate A B b).re/2
  let F (p : ℝ×ℝ) := realExteriorDensity A B b N p.2 p.1
  let M := Real.exp (|Real.log A-Real.log B|/2)
  obtain ⟨δ,δp,hr⟩ := realExterior_phase_damping h
  have Ca : ContinuousOn (fun t : ℝ => reflectionAmplitude A B b (t:ℂ)) (Ioi 0) := by
    intro t (ht : 0 < t)
    have R := reflectionAmplitude_differentiableAt hA hB hb
      (z := (t:ℂ)) (by simpa only [ofReal_re] using ht.le) (ofReal_ne_zero.mpr ht.ne')
    exact (R.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
  have mA : AEStronglyMeasurable (fun p : ℝ×ℝ => reflectionAmplitude A B b (p.2:ℂ))
      ((volume.restrict (univ : Set ℝ)).prod positiveVolume) :=
    (Ca.aestronglyMeasurable measurableSet_Ioi).comp_snd
  have P : Continuous (fun p : ℝ×ℝ => (p.2:ℂ)^N) := by fun_prop
  have C : Continuous (fun p : ℝ×ℝ =>
      Complex.exp (-(p.2:ℂ)*((realReflectionPhase A B b p.1:ℂ)-((Real.pi*A*b:ℝ):ℂ)*I))) := by
    unfold realReflectionPhase
    fun_prop
  have mF : AEStronglyMeasurable F ((volume.restrict (univ : Set ℝ)).prod positiveVolume) :=
    (P.aestronglyMeasurable.mul mA).mul C.aestronglyMeasurable
  have iF : Integrable F ((volume.restrict (univ : Set ℝ)).prod positiveVolume) := by
    apply integrable_of_gamma_damping (W := W) (a := δ) (M := M) hN (half_pos h) δp
      (Real.exp_pos _).le mF
    have H : ∀ᵐ p ∂(volume.restrict (univ : Set ℝ)).prod positiveVolume, 0 < p.2 :=
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [H] with p hp
    have G := norm_reflectionAmplitude_le hA hB hb (z := (p.2:ℂ))
      (by simpa only [ofReal_re] using hp.le) (ofReal_ne_zero.mpr hp.ne')
    have E :
        ‖Complex.exp (-(p.2:ℂ)*((realReflectionPhase A B b p.1:ℂ)-((Real.pi*A*b:ℝ):ℂ)*I))‖ ≤
          Real.exp (-(W+δ*|p.1|)*p.2) := by
      rw [norm_exp,Real.exp_le_exp]
      simp only [mul_re,neg_re,neg_im,ofReal_re,ofReal_im,sub_re,I_re,I_im,mul_zero,zero_mul,sub_zero,neg_zero]
      have R := mul_le_mul_of_nonneg_right (hr p.1) hp.le
      unfold W
      nlinarith only [R]
    unfold F realExteriorDensity
    rw [norm_mul,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hp.le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left G (pow_nonneg hp.le N)) E (norm_nonneg _) (by positivity)).trans_eq
      (by change p.2^N*M*_ = M*_; ring)
  change Integrable (F ∘ Prod.swap) (positiveVolume.prod volume)
  simpa only [Measure.restrict_univ] using iF.swap

theorem realExteriorMoment_eq_radial {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    {N : ℕ} (hN : 2 ≤ N) (h : 0 < (realExteriorRate A B b).re) :
    realExteriorMoment A B b N =
      ∫ q in Ioi (0:ℝ), (q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)*
        Complex.exp (-(q:ℂ)*realExteriorRate A B b)*barnesSaddleIntegral ((A+B)*b) 1 (q:ℂ) := by
  let K := (A+B)*b
  let c := barnesCenter K 1
  rw [realExteriorMoment,integral_prod _ (realExteriorDensity_integrable hA hB hb hN h)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with q hq
  let F := realExteriorDensity A B b N q
  let L := (q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)*Complex.exp (-(q:ℂ)*realExteriorRate A B b)
  have e (u : ℝ) : F (-(c+u)) = L*Complex.exp (-(q:ℂ)*(barnesAction K 1 u:ℂ)) := by
    unfold F realExteriorDensity L
    rw [realExteriorPhase_centered,ofReal_add,show (realExteriorRate A B b).re =
      realReflectionPhase A B b (-c) from realExteriorRate_re A B b]
    rw [mul_assoc ((q:ℂ)^N*reflectionAmplitude A B b (q:ℂ)),← Complex.exp_add]
    unfold realExteriorRate
    congr 1
    congr 1
    ring
  change (∫ u : ℝ, F u) = L*barnesSaddleIntegral K 1 (q:ℂ)
  rw [barnesSaddleIntegral,← integral_const_mul]
  calc
    _ = ∫ u : ℝ, F (-u) := (integral_neg_eq_self F volume).symm
    _ = ∫ u : ℝ, F (-(c+u)) :=
      (integral_add_left_eq_self (μ := volume) (f := fun u : ℝ => F (-u)) c).symm
    _ = _ := integral_congr_ae (Eventually.of_forall e)

end GLZ.ExteriorGamma
