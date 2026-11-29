module

public import GLZ.AiryRay
public import GLZ.PositiveAiryPath
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The cubic Airy integral can be taken on the vertical segment followed
by the infinite slant used for the hyperbolic contour comparison. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory GLZ.AirySeries
open scoped Topology

noncomputable def cubicContourAction (μ : ℝ) (z : ℂ) : ℂ := z^3/3+(μ:ℂ)*z

noncomputable def cubicContourKernel (μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (cubicContourAction μ z)

noncomputable def cubicSlantIntegral (μ B : ℝ) : ℂ :=
  (∫ y in (0:ℝ)..B, cubicContourKernel μ ((y:ℂ)*I))*I+
    (∫ r in Ioi (0:ℝ), cubicContourKernel μ ((r:ℂ)+((B+r:ℝ):ℂ)*I))*(1+I)

private theorem cubic_action_re (μ r y : ℝ) :
    (cubicContourAction μ ((r:ℂ)+(y:ℂ)*I)).re = r*(r^2/3-y^2+μ) := by
  have h := cubic_slant_real μ (y-r) r
  dsimp only at h
  rw [sub_add_cancel] at h
  unfold cubicContourAction
  rw [h]
  ring

private theorem cubic_action_re_le {μ r y : ℝ} (hr : 0 ≤ r) (hy : r ≤ y) :
    (cubicContourAction μ ((r:ℂ)+(y:ℂ)*I)).re ≤ -(2/3)*r^3+μ*r := by
  rw [cubic_action_re]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hy 2) hr
  linarith only [h]

private theorem cubic_real_major_integrable {μ : ℝ} (hm : 0 ≤ μ) :
    IntegrableOn (fun r : ℝ => Real.exp (-(2/3)*r^3+μ*r)) (Ioi 0) := by
  let C := 1+3*μ
  have k : 0 ≤ C := by unfold C; positivity
  have I₀ : IntegrableOn (fun t : ℝ => Real.exp (-(1/3)*t^3)) (Ioi 0) := by
    simpa only [Real.rpow_zero,one_mul,show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 0) (b := 1/3)
        (by norm_num) (by norm_num) (by norm_num))
  apply (I₀.const_mul (Real.exp (μ*C))).mono'
  · exact (by fun_prop : Continuous (fun r : ℝ => Real.exp (-(2/3)*r^3+μ*r))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)]
      with r (hr : 0 < r)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,Real.exp_le_exp]
    by_cases h : r ≤ C
    · linarith only [mul_le_mul_of_nonneg_left h hm,pow_nonneg hr.le 3]
    · have h₁ : 1 ≤ r := by unfold C at h; linarith
      have h₂ : 3*μ ≤ r := by unfold C at h; linarith
      have h₃ : r ≤ r^2 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr h₁)]
      have u := mul_le_mul_of_nonneg_right (h₂.trans h₃) hr.le
      linarith only [u,mul_nonneg hm k]

private theorem cubic_integrable_graph {μ : ℝ} (hm : 0 ≤ μ) {Y : ℝ → ℝ}
    (cY : Continuous Y) (hY : ∀ r > 0, r ≤ Y r) :
    IntegrableOn (fun r : ℝ => cubicContourKernel μ ((r:ℂ)+(Y r:ℂ)*I)) (Ioi 0) := by
  have C : Continuous (fun r : ℝ => cubicContourKernel μ ((r:ℂ)+(Y r:ℂ)*I)) := by
    unfold cubicContourKernel cubicContourAction
    fun_prop
  apply (cubic_real_major_integrable hm).mono' C.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)]
    with r (hr : 0 < r)
  rw [cubicContourKernel,Complex.norm_exp,Real.exp_le_exp]
  exact cubic_action_re_le hr.le (hY r hr)

private theorem affine_primitive {F G : ℂ → ℂ} (hF : Continuous F)
    (dG : ∀ z, HasDerivAt G (F z) z) (a s : ℂ) (u v : ℝ) :
    (∫ t in u..v, F ((t:ℂ)*s+a))*s = G ((v:ℂ)*s+a)-G ((u:ℂ)*s+a) := by
  let P (t : ℝ) := (t:ℂ)*s+a
  have cP : Continuous P := by unfold P; fun_prop
  have dP (t : ℝ) : HasDerivAt P s t := by
    have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa only [P,one_mul] using (h.mul_const s).add_const a
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (dG (P t)).comp t (dP t))
    (((hF.comp cP).mul continuous_const : Continuous (fun x => F (P x)*s)).intervalIntegrable u v)

private theorem sqrt_three_bounds : 1 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p := Real.sqrt_nonneg 3
  constructor <;> nlinarith

private theorem cubic_join_tends_zero {μ B : ℝ} (hm : 0 ≤ μ) (hB : 0 ≤ B) :
    Tendsto (fun r : ℝ => (∫ y in B+r..Real.sqrt 3*r,
      cubicContourKernel μ ((r:ℂ)+(y:ℂ)*I))*I) atTop (𝓝 0) := by
  let j (r : ℝ) := (∫ y in B+r..Real.sqrt 3*r, cubicContourKernel μ ((r:ℂ)+(y:ℂ)*I))*I
  let H (r : ℝ) := (B+3*r)*Real.exp (-r)
  have T : Tendsto H atTop (𝓝 0) := by
    have x := (tendsto_const_nhds (x := B)).mul Real.tendsto_exp_neg_atTop_nhds_zero
    have y := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (3:ℝ)
    simpa only [H,add_mul,pow_one,mul_zero,zero_add,mul_assoc] using x.add y
  have eventual : ∀ᶠ r in (atTop : Filter ℝ), ‖j r‖ ≤ H r := by
    filter_upwards [eventually_ge_atTop (3+μ)] with r hr
    have rp : 0 ≤ r := by linarith
    have r3 : 3 ≤ r := by linarith
    have rs := mul_le_mul_of_nonneg_right sqrt_three_bounds.1 rp
    have ru := mul_le_mul_of_nonneg_right sqrt_three_bounds.2 rp
    have r2 : (3/2)*(μ+1) ≤ r^2 := by
      have H := mul_le_mul_of_nonneg_right r3 rp
      linarith only [H,hr,hm]
    have rate : -(2/3)*r^3+μ*r ≤ -r := by
      have U := mul_le_mul_of_nonneg_right r2 rp
      linarith only [U]
    have bound (y : ℝ) (hy : y ∈ uIoc (B+r) (Real.sqrt 3*r)) :
        ‖cubicContourKernel μ ((r:ℂ)+(y:ℂ)*I)‖ ≤ Real.exp (-r) := by
      have yr : r ≤ y := (le_min (by linarith only [hB])
        (by simpa only [one_mul] using rs)).trans hy.1.le
      rw [cubicContourKernel,Complex.norm_exp,Real.exp_le_exp]
      exact (cubic_action_re_le rp yr).trans rate
    have Q := intervalIntegral.norm_integral_le_of_norm_le_const bound
    have L : |Real.sqrt 3*r-(B+r)| ≤ B+3*r := by
      rw [abs_le]
      simp only [one_mul] at rs
      constructor <;> linarith only [rs,ru,rp,hB]
    unfold j H
    rw [norm_mul,norm_I,mul_one]
    exact Q.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left L (Real.exp_pos (-r)).le)
  exact squeeze_zero_norm' eventual T

private theorem direction_as_slope :
    2*rayDirection = 1+(Real.sqrt 3:ℂ)*I := by
  rw [rayDirection,Complex.exp_mul_I,← ofReal_cos,← ofReal_sin,
    Real.cos_pi_div_three,Real.sin_pi_div_three]
  push_cast
  ring

private theorem direction_cubed : rayDirection^3 = -(1:ℂ) := by
  rw [rayDirection,← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem airyValue_eq_cubicSlant {μ B : ℝ} (hm : 0 ≤ μ) (hB : 0 ≤ B) :
    rayValue μ = (cubicSlantIntegral μ B).im := by
  let F := cubicContourKernel μ
  let a : ℂ := 1+(Real.sqrt 3:ℂ)*I
  let r (t : ℝ) := (t:ℂ)*a
  let s (t : ℝ) := (t:ℂ)*(1+I)+(B:ℂ)*I
  let V := (∫ y in (0:ℝ)..B, F ((y:ℂ)*I))*I
  have cF : Differentiable ℂ F := by unfold F cubicContourKernel cubicContourAction; fun_prop
  obtain ⟨G,dG⟩ := cF.isExactOn_univ
  have d (z : ℂ) := dG z (mem_univ z)
  have r_eq (t : ℝ) : r t = (t:ℂ)+((Real.sqrt 3*t:ℝ):ℂ)*I := by
    unfold r a
    push_cast
    ring
  have s_eq (t : ℝ) : s t = (t:ℂ)+((B+t:ℝ):ℂ)*I := by
    unfold s
    push_cast
    ring
  have ir : IntegrableOn (fun t => F (r t)) (Ioi 0) := by
    simp only [r_eq,F]
    refine cubic_integrable_graph hm (by fun_prop) (fun t ht => ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right sqrt_three_bounds.1 ht.le
  have is : IntegrableOn (fun t => F (s t)) (Ioi 0) := by
    simp only [s_eq,F]
    exact cubic_integrable_graph hm (by fun_prop) (fun t _ => by linarith)
  have E (t : ℝ) :
      (∫ x in (0:ℝ)..t, F (r x))*a-(V+(∫ x in (0:ℝ)..t, F (s x))*(1+I)) =
        (∫ y in B+t..Real.sqrt 3*t, F ((t:ℂ)+(y:ℂ)*I))*I := by
    have R := affine_primitive cF.continuous d 0 a 0 t
    have S := affine_primitive cF.continuous d ((B:ℂ)*I) (1+I) 0 t
    have P := affine_primitive cF.continuous d 0 I 0 B
    have J := affine_primitive cF.continuous d (t:ℂ) I (B+t) (Real.sqrt 3*t)
    simp only [ofReal_zero,zero_mul,add_zero,zero_add,add_comm _ (t:ℂ)] at R S P J
    change (∫ x in (0:ℝ)..t, F (r x))*a = G (r t)-G 0 at R
    change (∫ x in (0:ℝ)..t, F (s x))*(1+I) = G (s t)-G ((B:ℂ)*I) at S
    change V = G ((B:ℂ)*I)-G 0 at P
    change ((∫ y in B+t..Real.sqrt 3*t, F ((t:ℂ)+(y:ℂ)*I))*I) =
      G ((t:ℂ)+((Real.sqrt 3*t:ℝ):ℂ)*I)-G ((t:ℂ)+((B+t:ℝ):ℂ)*I) at J
    rw [← r_eq,← s_eq] at J
    rw [R,S,P,J]
    ring
  have R₁ := intervalIntegral_tendsto_integral_Ioi 0 ir (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  have S₁ := intervalIntegral_tendsto_integral_Ioi 0 is (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  have H := (R₁.mul_const a).sub ((S₁.mul_const (1+I)).const_add V)
  have T := cubic_join_tends_zero hm hB
  have X : (∫ t in Ioi (0:ℝ), F (r t))*a = cubicSlantIntegral μ B := by
    have eq := tendsto_nhds_unique (H.congr' (Eventually.of_forall E)) T
    have V₀ : V+(∫ t in Ioi (0:ℝ), F (s t))*(1+I) = cubicSlantIntegral μ B := by
      simp only [V,F,s_eq,cubicSlantIntegral]
    rw [V₀] at eq
    exact sub_eq_zero.mp eq
  let K (u : ℝ) := Complex.exp ((-(1/3:ℝ)*u^3:ℝ)+(μ:ℂ)*(u:ℂ)*rayDirection)
  have fR (t : ℝ) : F (r t) = K (2*t) := by
    unfold F cubicContourKernel cubicContourAction r a K
    rw [← direction_as_slope]
    congr 1
    push_cast
    rw [mul_pow ((t:ℂ)) _,mul_pow (2:ℂ),direction_cubed]
    ring
  have c := integral_comp_mul_left_Ioi' K 0 (b := 2) (by norm_num)
  change (2:ℝ) • (∫ t in Ioi (0:ℝ), K (2*t)) = ∫ t in Ioi (2*(0:ℝ)), K t at c
  rw [mul_zero,Complex.real_smul] at c
  rw [← X]
  unfold rayValue
  change (∫ t in Ioi (0:ℝ), rayDirection*K t).im = ((∫ t in Ioi (0:ℝ), F (r t))*a).im
  rw [integral_const_mul,← c]
  rw [show a = 2*rayDirection from direction_as_slope.symm]
  simp only [fR,ofReal_ofNat]
  congr 1
  ring

end GLZ.PositivePhase
