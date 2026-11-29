module

public import GLZ.WaveFourier
public import GLZ.GammaExpectation

/-! Gamma averages of the normalized residue amplitude. The first-mode
error is split at |W| so the local Binet bound is used on the bulk and
the global bound only on the lower tail. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex MeasureTheory Set GammaExpectation

noncomputable def meanAmplitude (b r m : ℝ) (W : ℂ) : ℂ :=
  WeightedLaplace.scaled (normalizedAmplitude b r) m W/(Real.Gamma m:ℂ)

private theorem kernel_one_real (m : ℝ) {t : ℝ} (ht : 0 < t) :
    GammaLaplace.kernel m 1 t = ((t^(m-1)*Real.exp (-t):ℝ):ℂ) := by
  have q : (t:ℂ)^((m:ℂ)-1) = ((t^(m-1):ℝ):ℂ) := by rw [ofReal_cpow ht.le]; push_cast; rfl
  simp only [GammaLaplace.kernel, q, neg_one_mul, ofReal_mul, ofReal_exp, ofReal_neg]

theorem meanAmplitude_integral (b r m : ℝ) (W : ℂ) :
    meanAmplitude b r m W =
      ∫ t in Ioi (0:ℝ), (density m t:ℂ)*normalizedAmplitude b r ((t:ℂ)/W) := by
  rw [meanAmplitude, WeightedLaplace.scaled, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [kernel_one_real m ht, density, ofReal_div]
  ring

theorem norm_meanAmplitude_le {b r m : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hm : 0 < m)
    {W : ℂ} (hw : 0 < W.re) (hrw : r < ‖W‖) :
    ‖meanAmplitude b r m W‖ ≤ growthConstant b*(1-r/‖W‖)⁻¹^m := by
  have bnd := WeightedLaplace.scaled_norm_le hm hr
    (fun w h => normalizedAmplitude_bound hb hr h) hw hrw
  have gp := Real.Gamma_pos_of_pos hm
  rw [meanAmplitude, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos gp]
  exact (div_le_iff₀ gp).mpr bnd

private theorem local_amplitude_error {b r : ℝ} (hb : 1/2 ≤ b) (hr : 0 ≤ r)
    {z : ℂ} (hz : 0 < z.re) (zn : 1 ≤ ‖z‖) :
    ‖normalizedAmplitude b r z-1‖ ≤ (11/9:ℝ)/‖z‖+
      (20/9:ℝ)*(Real.exp (r*‖z‖)-1) := by
  let D := Complex.exp (logAmplitude b z)
  let F := hyperFactor b r z
  have dn : ‖logAmplitude b z‖ ≤ 11/18 :=
    (logAmplitude_norm_le hb hz).trans (div_le_self (by norm_num) zn)
  have hD : ‖D-1‖ ≤ (11/9:ℝ)/‖z‖ := calc
    _ ≤ 2*‖logAmplitude b z‖ := Complex.norm_exp_sub_one_le (dn.trans (by norm_num))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (logAmplitude_norm_le hb hz) (by norm_num : 0 ≤ (2:ℝ))
      convert h using 1
      ring
  have Dn : ‖D‖ ≤ 20/9 := by
    have E := norm_add_le (D-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at E
    linarith [hD.trans (div_le_self (by norm_num : 0 ≤ (11/9:ℝ)) zn)]
  have hf : ‖F-1‖ ≤ Real.exp (r*‖z‖)-1 :=
    norm_hyperFactor_sub_one_le (by linarith : 0 < b) hr hz
  have eq : normalizedAmplitude b r z-1 = (D-1)+D*(F-1) := by
    dsimp [normalizedAmplitude,D,F]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add hD (mul_le_mul Dn hf (norm_nonneg _) (by norm_num))

private theorem integral_density_integrable {m : ℝ} (hm : 0 < m) :
    IntegrableOn (density m) (Ioi 0) := by
  simpa using (density_mul_integrable (m := m) (u := 0) (s := 0) (by linarith) (by norm_num))

private theorem integral_density_exp_integrable {m s : ℝ} (hm : 0 < m) (hs : s < 1) :
    IntegrableOn (fun t => density m t*Real.exp (s*t)) (Ioi 0) := by
  simpa using (density_mul_integrable (m := m) (u := 0) (s := s) (by linarith) hs)

private theorem integral_density_inv_integrable {m : ℝ} (hm : 1 < m) :
    IntegrableOn (fun t => density m t*t⁻¹) (Ioi 0) := by
  simpa only [Real.rpow_neg_one, zero_mul, Real.exp_zero, mul_one] using
    (density_mul_integrable (m := m) (u := -1) (s := 0) (by linarith) (by norm_num))

private theorem integral_density_inv {m : ℝ} (hm : 1 < m) :
    (∫ t in Ioi (0:ℝ), density m t*t⁻¹) = (m-1)⁻¹ := by
  have g := integral_power (m := m) (u := -1) (by linarith)
  simp only [Real.rpow_neg_one, ← sub_eq_add_neg] at g
  have e : Real.Gamma m = (m-1)*Real.Gamma (m-1) := by
    nth_rewrite 1 [show m = (m-1)+1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [g, e, div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos (by linarith)).ne', one_mul]

/-- A first-frequency error bound before numerical specialization. The only
tail term is the normalized mass below the first frequency's modulus. -/
theorem meanAmplitude_first_error {b r m : ℝ} (hb : 1/2 ≤ b) (hr : 0 ≤ r) (hm : 1 < m)
    {W : ℂ} (hw : 0 < W.re) (hrW : r < ‖W‖) :
    ‖meanAmplitude b r m W-1‖ ≤
      ((11/9:ℝ)*‖W‖)/(m-1)+(20/9:ℝ)*((1-r/‖W‖)⁻¹^m-1)+
        (growthConstant b*Real.exp r+1)*(∫ t in Ioc (0:ℝ) ‖W‖, density m t) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let w := ‖W‖
  let s := r/w
  let F (t : ℝ) := normalizedAmplitude b r ((t:ℂ)/W)
  let K := growthConstant b*Real.exp r+1
  have mp : 0 < m := by linarith
  have bp : 0 < b := by linarith
  have wp : 0 < w := hr.trans_lt hrW
  have wn : W ≠ 0 := norm_pos_iff.mp wp
  have slt : s < 1 := (div_lt_one wp).mpr hrW
  have sn : 0 ≤ s := div_nonneg hr wp.le
  have pos (t : ℝ) (ht : 0 < t) : 0 < ((t:ℂ)/W).re := by
    rw [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
    exact mul_pos ht (div_pos hw (normSq_pos.mpr wn))
  have nrm (t : ℝ) (ht : 0 < t) : ‖(t:ℂ)/W‖ = t/w := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have Fbound (t : ℝ) (ht : 0 < t) : ‖F t‖ ≤ growthConstant b*Real.exp (s*t) := by
    have h := normalizedAmplitude_bound bp hr (pos t ht)
    rw [nrm t ht, show r*(t/w) = s*t by dsimp [s]; ring] at h
    exact h
  have it : Integrable (fun t => density m t) μ := integral_density_integrable mp
  have ie : Integrable (fun t => density m t*Real.exp (s*t)) μ := integral_density_exp_integrable mp slt
  have ae : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have cf : ContinuousOn F (Ioi (0:ℝ)) :=
    (normalizedAmplitude_differentiableOn bp hr).continuousOn.comp
      (continuous_ofReal.div_const W).continuousOn (fun t ht => pos t ht)
  have intF : Integrable (fun t => (density m t:ℂ)*F t) μ := by
    apply (ie.const_mul (growthConstant b)).mono'
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable it.aestronglyMeasurable).mul
        (cf.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_nonneg mp ht)]
      have h := mul_le_mul_of_nonneg_left (Fbound t ht) (density_nonneg mp ht)
      convert h using 1
      ring
  have intC : Integrable (fun t => (density m t:ℂ)) μ :=
    it.ofReal
  have expTerm : Integrable (fun t => density m t*(Real.exp (s*t)-1)) μ := by
    have h := ie.sub it
    change Integrable (fun t => density m t*Real.exp (s*t)-density m t) μ at h
    simpa only [mul_sub, mul_one] using h
  have ti : Integrable (fun t => density m t*t⁻¹) μ := integral_density_inv_integrable hm
  let L (t : ℝ) := (11/9:ℝ)*w*(density m t*t⁻¹)
  let E (t : ℝ) := (20/9:ℝ)*(density m t*(Real.exp (s*t)-1))
  let T (t : ℝ) := K*((Ioc (0:ℝ) w).indicator (density m) t)
  have itT : Integrable T μ :=
    (it.indicator measurableSet_Ioc).const_mul K
  have mean_eq : meanAmplitude b r m W-1 =
      ∫ t, (density m t:ℂ)*(F t-1) ∂μ := by
    rw [meanAmplitude_integral]
    have h : (∫ t, (density m t:ℂ) ∂μ) = 1 := by
      change (∫ t in Ioi (0:ℝ), (density m t:ℂ)) = 1
      calc
        _ = Complex.ofReal (∫ t in Ioi (0:ℝ), density m t) := integral_ofReal (f := density m)
        _ = _ := by rw [integral_density mp, ofReal_one]
    simp_rw [mul_sub, mul_one]
    rw [integral_sub intF intC, h]
  rw [mean_eq]
  have bnd : ‖∫ t, (density m t:ℂ)*(F t-1) ∂μ‖ ≤ ∫ t, L t+E t+T t ∂μ := by
    apply norm_integral_le_of_norm_le (((ti.const_mul _).add (expTerm.const_mul _)).add itT)
    filter_upwards [ae] with t ht
    change ‖(density m t:ℂ)*(F t-1)‖ ≤ L t+E t+T t
    have dn := density_nonneg mp ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg dn]
    have hp : 0 ≤ density m t*(Real.exp (s*t)-1) :=
      mul_nonneg dn (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg sn ht.le)))
    by_cases h : w < t
    · have one : 1 ≤ ‖(t:ℂ)/W‖ := by rw [nrm t ht]; exact (one_le_div wp).mpr h.le
      have D := local_amplitude_error hb hr (pos t ht) one
      have qe : r*‖(t:ℂ)/W‖ = s*t := by rw [nrm t ht]; dsimp [s]; ring
      have qi : (11/9:ℝ)/‖(t:ℂ)/W‖ = ((11/9:ℝ)*w)*t⁻¹ := by
        rw [nrm t ht, div_eq_mul_inv, inv_div]
        ring
      rw [qe, qi] at D
      have H := mul_le_mul_of_nonneg_left D dn
      have htW : t ∉ Ioc (0:ℝ) w := fun e => (not_le_of_gt h) e.2
      dsimp only [L,E,T]
      rw [indicator_of_notMem htW, mul_zero, add_zero]
      convert H using 1
      ring
    · have hw' : t ≤ w := le_of_not_gt h
      have e : s*t ≤ r := by
        change r/w*t ≤ r
        calc
          _ ≤ r/w*w := mul_le_mul_of_nonneg_left hw' sn
          _ = _ := div_mul_cancel₀ _ wp.ne'
      have H : ‖F t-1‖ ≤ K := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one]
        exact add_le_add (Fbound t ht |>.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
            (Real.exp_pos _).le)) le_rfl
      have Lp : 0 ≤ L t := by dsimp [L]; positivity
      have Ep : 0 ≤ E t := mul_nonneg (by norm_num) hp
      have Tq : T t = K*density m t := by
        dsimp only [T]
        rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) w from ⟨ht,hw'⟩)]
      rw [Tq]
      have H' := mul_le_mul_of_nonneg_left H dn
      linarith
  have tiL : Integrable L μ := ti.const_mul _
  have tiE : Integrable E μ := expTerm.const_mul _
  have addInt : (∫ t, L t+E t+T t ∂μ) = (∫ t, L t ∂μ)+(∫ t, E t ∂μ)+(∫ t, T t ∂μ) := by
    calc
      _ = (∫ t, L t+E t ∂μ)+(∫ t, T t ∂μ) := integral_add (tiL.add tiE) itT
      _ = _ := congrArg (· + (∫ t, T t ∂μ)) (integral_add tiL tiE)
  rw [addInt] at bnd
  have l : (∫ t, L t ∂μ) = (11/9:ℝ)*w/(m-1) := by
    rw [show (∫ t, L t ∂μ) = (11/9:ℝ)*w*(∫ t, density m t*t⁻¹ ∂μ) by
      simpa [L] using integral_const_mul ((11/9:ℝ)*w) (fun t => density m t*t⁻¹),
      integral_density_inv hm]
    exact (div_eq_mul_inv _ _).symm
  have e : (∫ t, E t ∂μ) = (20/9:ℝ)*((1-s)⁻¹^m-1) := by
    have h := integral_sub ie it
    change (∫ t, density m t*Real.exp (s*t)-density m t ∂μ) = _ at h
    calc
      _ = (20/9:ℝ)*(∫ t, density m t*(Real.exp (s*t)-1) ∂μ) := integral_const_mul _ _
      _ = _ := by
        rw [show (∫ t, density m t*(Real.exp (s*t)-1) ∂μ) =
          (∫ t, density m t*Real.exp (s*t) ∂μ)-(∫ t, density m t ∂μ) by
            simpa only [mul_sub, mul_one] using h]
        change _ * ((∫ t in Ioi (0:ℝ), density m t*Real.exp (s*t))-
          (∫ t in Ioi (0:ℝ), density m t)) = _
        rw [integral_exp mp slt, integral_density mp]
  have t : (∫ t, T t ∂μ) = K*(∫ t in Ioc (0:ℝ) w, density m t) := by
    rw [show (∫ t, T t ∂μ) = K*(∫ t, (Ioc (0:ℝ) w).indicator (density m) t ∂μ) by
      exact integral_const_mul _ _,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  rw [l,e,t] at bnd
  exact bnd

end GLZ.WaveNodes
