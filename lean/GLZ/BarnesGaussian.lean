module

public import GLZ.BarnesGaussianLocal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma

/-! Integrating the quadratic comparison gives an explicit Gaussian
error with a separate exponential contribution from the two tails. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Filter Set MeasureTheory

private theorem gaussian_cubic_mass {d : ℝ} (dp : 0 < d) :
    (∫ x in Ioi (0:ℝ), x^3*Real.exp (-d*x^2)) = 1/(2*d^2) := by
  have H := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := d)
    (by norm_num) (by norm_num) dp
  have G : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one,mul_one]
  norm_num [Real.rpow_natCast,Real.rpow_two,G] at H
  calc
    _ = ∫ x in Ioi (0:ℝ), x^3*Real.exp (-(d*x^2)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [show -d*x^2 = -(d*x^2) by ring]
    _ = (d^2)⁻¹*(1/2) := H
    _ = _ := by
      simp only [one_div,mul_inv]
      ring

private noncomputable def barnesGaussianTailEnvelope (d t : ℝ) : ℝ :=
  2*Real.exp (-d*(1/10+(39/100)*(t-1/2)))

private theorem barnesGaussianTail_integrable {d : ℝ} (dp : 0 < d) :
    IntegrableOn (barnesGaussianTailEnvelope d) (Ioi 0) := by
  have e (t : ℝ) : barnesGaussianTailEnvelope d t =
      (2*Real.exp ((19/200)*d))*Real.exp ((-(39/100)*d)*t) := by
    unfold barnesGaussianTailEnvelope
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [show barnesGaussianTailEnvelope d = _ from funext e]
  exact (integrableOn_exp_mul_Ioi (a := -(39/100)*d) (by linarith only [dp]) 0).const_mul _

private theorem barnesGaussianTail_mass {d : ℝ} (dp : 0 < d) :
    (∫ x in Ioi (1/2:ℝ), barnesGaussianTailEnvelope d x) =
      2*Real.exp (-d/10)/((39/100)*d) := by
  have E (t : ℝ) : barnesGaussianTailEnvelope d t =
      (2*Real.exp ((19/200)*d))*Real.exp ((-(39/100)*d)*t) := by
    unfold barnesGaussianTailEnvelope
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [E]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith only [dp]),div_eq_mul_inv,div_eq_mul_inv]
  have h : Real.exp ((19/200)*d)*Real.exp ((-(39/100)*d)*(1/2)) = Real.exp (-d/10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h]
  simp only [neg_mul,neg_inv]
  ring

theorem norm_barnesSaddleIntegral_sub_gaussian {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 < Y)
    {w : ℂ} (hw : 0 < w.re) :
    let z := (barnesCurvature B Y:ℂ)*w
    ‖barnesSaddleIntegral B Y w-(∫ u : ℝ, Complex.exp (-z*((u^2/2:ℝ):ℂ)))‖ ≤
      (9/40)*‖z‖/(((5/12)*z.re)^2)+4*Real.exp (-z.re/10)/((39/100)*z.re) := by
  let A := barnesCurvature B Y
  let b := B/A
  let z := (A:ℂ)*w
  let d := (5/12)*z.re
  let C := (9/40)*‖z‖
  let f (u : ℝ) := Complex.exp (-w*(barnesAction B Y u:ℂ))
  let g (u : ℝ) := Complex.exp (-z*((u^2/2:ℝ):ℂ))
  let F (u : ℝ) := ‖f u-g u‖
  let G (t : ℝ) := C*t^3*Real.exp (-d*t^2)
  let T := (Ioi (1/2:ℝ)).indicator (barnesGaussianTailEnvelope z.re)
  let M (t : ℝ) := G t+T t
  have Ap : 0 < A := by unfold A barnesCurvature; positivity
  have hb : b ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hB Ap.le,(div_le_one Ap).mpr ?_⟩
    unfold A barnesCurvature
    exact (Real.le_sqrt hB (by positivity)).mpr (by nlinarith only [sq_nonneg Y])
  have zp : 0 < z.re := by
    simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos Ap hw
  have dp : 0 < d := by unfold d; positivity
  have eq (u : ℝ) : f u = Complex.exp (-z*(barnesNormalizedAction b u:ℂ)) := by
    unfold f z b A
    rw [barnesAction_eq_normalized B hY,ofReal_mul]
    congr 1
    ring
  have iG₀ : IntegrableOn (fun t : ℝ => t^3*Real.exp (-d*t^2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq dp (s := 3) (by norm_num)
    simpa only [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] using h
  have iG : IntegrableOn G (Ioi 0) := by unfold G; simp_rw [mul_assoc]; exact iG₀.const_mul C
  have mG : (∫ t in Ioi (0:ℝ), G t) = C/(2*d^2) := by
    unfold G
    simp_rw [mul_assoc]
    rw [integral_const_mul,gaussian_cubic_mass dp]
    ring
  have iT : IntegrableOn T (Ioi 0) := (barnesGaussianTail_integrable zp).indicator measurableSet_Ioi
  have mT : (∫ t in Ioi (0:ℝ), T t) = 2*Real.exp (-z.re/10)/((39/100)*z.re) := by
    unfold T
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1/2)),barnesGaussianTail_mass zp]
  have iM : IntegrableOn M (Ioi 0) := iG.add iT
  have bF {u t : ℝ} (tp : 0 < t) (e : |u| = t) : F u ≤ M t := by
    unfold F g M
    rw [eq]
    rcases le_or_gt t (1/2) with h | h
    · have K := norm_barnesNormalized_exp_sub_quadratic hb (e.symm ▸ h) zp.le
      rw [e,← sq_abs u,e] at K
      rw [show -(5/12:ℝ)*z.re = -d by unfold d; ring] at K
      rw [← sq_abs u,e]
      apply K.trans
      change G t ≤ G t+(Ioi (1/2:ℝ)).indicator (barnesGaussianTailEnvelope z.re) t
      rw [indicator_of_notMem (not_lt_of_ge h),add_zero]
    · have K := norm_barnesNormalized_exp_sub_quadratic_tail hb (e.symm ▸ h.le) zp.le
      rw [e] at K
      apply K.trans
      change barnesGaussianTailEnvelope z.re t ≤ G t+(Ioi (1/2:ℝ)).indicator (barnesGaussianTailEnvelope z.re) t
      rw [indicator_of_mem h]
      exact le_add_of_nonneg_left (by unfold G C; positivity)
  have cF : Continuous F := by unfold F f g barnesAction; fun_prop
  have pos {v : ℝ → ℝ} (cv : Continuous v) (hv₀ : ∀ t : ℝ, 0 ≤ v t)
      (hv : ∀ t : ℝ, 0 < t → v t ≤ M t) :
      (∫ t in Ioi (0:ℝ), v t) ≤ ∫ t in Ioi (0:ℝ), M t := by
    have E : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), v t ≤ M t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hv t ht
    have B : IntegrableOn v (Ioi 0) := iM.mono' cv.aestronglyMeasurable
      (E.mono fun t ht => by rw [Real.norm_of_nonneg (hv₀ t)]; exact ht)
    exact integral_mono_ae B iM E
  have iF : Integrable f := (norm_barnesSaddleIntegral_le B hY hw).1
  have iQ : Integrable g := by
    have h : 0 < (z/2).re := by
      rw [div_eq_mul_inv,show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ) by norm_num,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      positivity
    convert integrable_cexp_neg_mul_sq h using 1
    funext t
    unfold g
    push_cast
    congr 1
    ring
  have iE : Integrable F := (iF.sub iQ).norm
  have hP := pos cF (fun _ => norm_nonneg _) (fun t ht => bF ht (abs_of_pos ht))
  have hN := pos (cF.comp continuous_neg) (fun _ => norm_nonneg _) (fun t ht => by
    apply bF ht
    rw [abs_neg,abs_of_pos ht])
  have E :
      (∫ u, F u) ≤ 2*(C/(2*d^2)+2*Real.exp (-z.re/10)/((39/100)*z.re)) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi iE.integrableOn iE.integrableOn,
      show (∫ u in Iic (0:ℝ), F u) = ∫ u in Ioi (0:ℝ), F (-u) by rw [integral_comp_neg_Ioi,neg_zero]]
    have K : (∫ t in Ioi (0:ℝ), M t) = C/(2*d^2)+2*Real.exp (-z.re/10)/((39/100)*z.re) := by
      unfold M
      rw [integral_add iG iT,mG,mT]
    rw [K] at hP hN
    exact (add_le_add hN hP).trans_eq (by ring)
  change ‖(∫ u, f u)-(∫ u, g u)‖ ≤ _
  rw [← integral_sub iF iQ]
  exact (norm_integral_le_integral_norm _).trans (E.trans_eq (by unfold d C; ring))

end GLZ.WaveNodes
