module

public import GLZ.ExteriorDoubleMoment
public import GLZ.IntegratedTaylor
public import GLZ.GammaExpectation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.Prod

/-! Exchange individual Taylor coefficients with the exterior Gamma
integrals on a fixed disk about the origin. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Polynomial Set Filter MeasureTheory Metric FormalMultilinearSeries
open scoped Polynomial Topology Set

noncomputable def positiveVolume : Measure ℝ := volume.restrict (Ioi (0:ℝ))

instance : SigmaFinite positiveVolume := by
  unfold positiveVolume
  infer_instance

theorem ae_positive_pair : ∀ᵐ p ∂positiveVolume.prod positiveVolume, 0 < p.1 ∧ 0 < p.2 := by
  have e : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_Ioi (a := (0:ℝ))).prod measurableSet_Ioi
  apply (Measure.ae_prod_iff_ae_ae e).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with y hy
  exact ⟨hx,hy⟩

noncomputable def nodeWeight (m : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^m*Complex.exp (-(t:ℂ))

theorem nodeWeight_continuous (m : ℕ) : Continuous (nodeWeight m) := by
  unfold nodeWeight
  fun_prop

theorem doubleKernel_measurable (A B : ℝ) (z : ℂ) :
    Measurable (fun p : ℝ×ℝ => doubleKernel A B p.1 p.2 z) := by
  have e (w : ℂ) : Measurable (fun t : ℝ => gammaFactor t w) := by
    unfold gammaFactor
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.mul_const w)).mul_const _
  exact ((e _).comp measurable_fst).mul ((e _).comp measurable_snd)

private noncomputable def localWeight (m : ℕ) (t : ℝ) : ℝ :=
  (t^m*Real.exp (-t))*(t^(1/2:ℝ)+t^(-(1/2:ℝ)))

theorem norm_nodeWeight {m : ℕ} {t : ℝ} (ht : 0 < t) :
    ‖nodeWeight m t‖ = t^m*Real.exp (-t) := by
  rw [nodeWeight,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_exp,neg_re,ofReal_re]

private theorem integrable_localWeight (m : ℕ) : Integrable (localWeight m) positiveVolume := by
  have h (u : ℝ) (hu : -1 < (m:ℝ)+u) :
      IntegrableOn (fun t : ℝ => t^((m:ℝ)+u)*Real.exp (-t)) (Ioi 0) := by
    have M := GLZ.GammaLaplace.gamma_majorant (m := (m:ℝ)+u+1) (by linarith) one_pos
    change Integrable _ (volume.restrict (Ioi 0))
    simpa only [add_sub_cancel_right,neg_one_mul] using M
  have g := (h (1/2) (by linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))])).add
    (h (-(1/2)) (by linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]))
  change Integrable (localWeight m) (volume.restrict (Ioi 0))
  apply g.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t (ht : 0 < t)
  simp only [Pi.add_apply,localWeight,Real.rpow_add ht,Real.rpow_natCast]
  ring

private theorem small_gammaFactor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {w : ℂ}, 0 < t → ‖w‖ ≤ 1/2 →
      ‖gammaFactor t w‖ ≤ C*(t^(1/2:ℝ)+t^(-(1/2:ℝ))) := by
  obtain ⟨D,Dp,g⟩ := reciprocal_gamma_growth
  refine ⟨D*Real.exp 4*(3/2), by positivity,?_⟩
  intro t w ht hw
  have wr : |w.re| ≤ 1/2 := (abs_re_le_norm w).trans hw
  have H : ‖(Gamma (1-w))⁻¹‖ ≤ D*Real.exp 4*(3/2) := calc
    _ ≤ D*Real.exp (8*‖w‖)*(1+‖w‖)^w.re := g w
    _ ≤ D*Real.exp 4*(3/2) := by
      have p : (1+‖w‖)^w.re ≤ 3/2 := calc
        _ ≤ (1+‖w‖)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w])
          (by linarith [(abs_le.mp wr).2])
        _ = 1+‖w‖ := Real.rpow_one _
        _ ≤ _ := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Dp.le)
        p (Real.rpow_nonneg (by positivity) _) (by positivity)
  have A : ‖Complex.exp (-(Real.log t:ℂ)*w)‖ = t^(-w.re) := by
    rw [Complex.norm_exp,Real.rpow_def_of_pos ht]
    congr 1
    simp only [mul_re,neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,zero_mul,sub_zero]
    ring
  have E : t^(-w.re) ≤ t^(1/2:ℝ)+t^(-(1/2:ℝ)) := by
    by_cases t1 : 1 ≤ t
    · exact (Real.rpow_le_rpow_of_exponent_le t1 (by linarith [(abs_le.mp wr).1])).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge ht (le_of_not_ge t1) (by linarith [(abs_le.mp wr).2])).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
  rw [gammaFactor,norm_mul,A]
  exact (mul_le_mul E H (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem polynomial_centered_series (p : ℂ[X]) :
    HasFPowerSeriesAt p.eval (ofScalars ℂ p.coeff) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards with z
  simp only [coeff_ofScalars,zero_add,smul_eq_mul]
  rw [p.eval_eq_sum_range]
  have H : HasSum (fun k : ℕ => p.coeff k*z^k)
      (∑ k ∈ Finset.range (p.natDegree+1), p.coeff k*z^k) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k),zero_mul]
  simpa only [mul_comm] using H

/-- Each reflected coefficient is the corresponding Taylor coefficient
of the double Gamma kernel integrated against the indicated node weights. -/
theorem normalizedNode_coefficient_double_moment {a : ℝ} (ha : 1 < a) (m n : ℕ) :
    ((m.factorial:ℂ)^2)*((normalizedNode (a/(a-1)^2) m).coeff n:ℂ) =
      ∫ p, (nodeWeight m p.1*nodeWeight m p.2)*
        taylorCoeffZero (doubleKernel (a-1) (1-a⁻¹) p.1 p.2) n ∂positiveVolume.prod positiveVolume := by
  let A := a-1
  let B := 1-a⁻¹
  let R := (2*(A+B))⁻¹
  let μ := positiveVolume.prod positiveVolume
  let F (z : ℂ) (p : ℝ×ℝ) := (nodeWeight m p.1*nodeWeight m p.2)*doubleKernel A B p.1 p.2 z
  let P : ℂ[X] := C ((m.factorial:ℂ)^2)*((normalizedNode (a/(a-1)^2) m).map Complex.ofRealHom)
  have Ap : 0 < A := by dsimp [A]; linarith
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have Rp : 0 < R := by dsimp [R]; positivity
  have R1 : A*R ≤ 1/2 := by
    dsimp only [R]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have R2 : B*R ≤ 1/2 := by
    dsimp only [R]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have rho (p : ℝ×ℝ) : Differentiable ℂ (fun z => F z p) :=
    (doubleKernel_entire A B p.1 p.2).const_mul _
  have Mf (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    ((((nodeWeight_continuous m).comp continuous_fst).mul
      ((nodeWeight_continuous m).comp continuous_snd)).measurable.mul
      (doubleKernel_measurable A B z)).aestronglyMeasurable
  obtain ⟨D,Dp,bnd⟩ := small_gammaFactor_bound
  let E (p : ℝ×ℝ) := D^2*(localWeight m p.1*localWeight m p.2)
  have hE : Integrable E μ := ((integrable_localWeight m).mul_prod (integrable_localWeight m)).const_mul _
  have nm (d : ℝ) (hd : 0 ≤ d) (z : ℂ) : ‖(d:ℂ)*z‖ = d*‖z‖ := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
  have hC : ∀ᵐ p ∂μ, ∀ z ∈ sphere (0:ℂ) R, ‖F z p‖ ≤ E p := by
    filter_upwards [ae_positive_pair] with p hp z hz
    have zw : ‖z‖ = R := by simpa only [mem_sphere,dist_zero_right] using hz
    have Ra : ‖(A:ℂ)*z‖ ≤ 1/2 := by rw [nm A Ap.le,zw]; exact R1
    have Rb : ‖-((B:ℂ)*z)‖ ≤ 1/2 := by rw [norm_neg,nm B Bp.le,zw]; exact R2
    unfold F doubleKernel E
    rw [norm_mul,norm_mul (gammaFactor _ _) _,norm_mul (nodeWeight _ _) _,
      norm_nodeWeight hp.1,norm_nodeWeight hp.2]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (bnd hp.1 Ra) (bnd hp.2 Rb)
      (norm_nonneg _) (mul_nonneg Dp.le (add_nonneg (Real.rpow_nonneg hp.1.le _)
        (Real.rpow_nonneg hp.1.le _))))
        (mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg hp.2.le _) (Real.exp_pos _).le))).trans_eq ?_
    unfold localWeight
    ring
  have J : (fun z => ∫ p, F z p ∂μ) =ᶠ[𝓝 (0:ℂ)] P.eval := by
    filter_upwards [ball_mem_nhds (0:ℂ) Rp] with z hz
    have zn : ‖z‖ ≤ R := (by simpa only [mem_ball,dist_zero_right] using hz : ‖z‖ < R).le
    have Ra : ‖(A:ℂ)*z‖ ≤ 1/2 := by rw [nm A Ap.le]; exact (mul_le_mul_of_nonneg_left zn Ap.le).trans R1
    have Rb : ‖(B:ℂ)*z‖ ≤ 1/2 := by rw [nm B Bp.le]; exact (mul_le_mul_of_nonneg_left zn Bp.le).trans R2
    have a₁ : 0 < (1-((A:ℝ):ℂ)*z).re := by
      rw [sub_re,one_re]
      linarith [(re_le_norm _).trans Ra]
    have b₁ : 0 < (1+((B:ℝ):ℂ)*z).re := by
      rw [add_re,one_re]
      linarith [(abs_le.mp ((abs_re_le_norm _).trans Rb)).1]
    simp only [A,B,ofReal_sub,ofReal_inv,ofReal_one] at a₁ b₁
    have q := normalizedNode_double_moment ha m z a₁ b₁
    rw [← Measure.prod_restrict] at q
    rw [← show P.eval z = (m.factorial:ℂ)^2*Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) by
      simp only [P,eval_mul,eval_C,eval_map,aeval_def,show algebraMap ℝ ℂ = Complex.ofRealHom from rfl]] at q
    exact q.symm
  have H := integrated_taylor_series (μ := μ) (F := F) (ae_of_all _ rho) Mf Rp hC hE
  have e := H.eq_formalMultilinearSeries_of_eventually (polynomial_centered_series P) J
  have C : (∫ p, taylorCoeffZero (fun z => F z p) n ∂μ) = P.coeff n :=
    congrFun (ofScalars_series_injective ℂ ℂ e) n
  simp only [P,coeff_C_mul,coeff_map,Complex.ofRealHom_eq_coe] at C
  rw [← C]
  apply integral_congr_ae
  filter_upwards with p
  simp only [taylorCoeffZero,F,A,B,iteratedDeriv_const_mul_field,mul_div_assoc]

end GLZ.ExteriorGamma
