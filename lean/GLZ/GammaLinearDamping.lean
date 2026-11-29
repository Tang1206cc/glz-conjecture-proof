module

public import GLZ.GammaLaplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Linear growth of the Laplace rate in the contour coordinate gives
absolute convergence of the two-variable Gamma integral. -/

@[expose] public section

namespace GLZ

open Complex Set MeasureTheory Filter

theorem gamma_linear_damping_le {N : ℕ} (hN : 2 ≤ N) {W a t : ℝ}
    (hW : 0 < W) (ha : 0 < a) (ht : 0 < t) (v : ℝ) :
    let k := min (W/2) a
    t^N*Real.exp (-(W+a*|v|)*t) ≤
      (2/k^2)*((1+v^2)⁻¹*(t^(N-2)*Real.exp (-(W/2)*t))) := by
  let k := min (W/2) a
  let T := k*(1+|v|)*t
  have kp : 0 < k := lt_min (half_pos hW) ha
  have Tp : 0 < T := by dsimp [T]; positivity
  have K₁ : k ≤ W/2 := min_le_left _ _
  have K₂ : k ≤ a := min_le_right _ _
  have M : W/2+k*(1+|v|) ≤ W+a*|v| := by
    linarith only [K₁,mul_le_mul_of_nonneg_right K₂ (abs_nonneg v)]
  have R : t^2*Real.exp (-T) ≤ 2/(k^2*(1+|v|)^2) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
    have h := Real.pow_div_factorial_le_exp T Tp.le 2
    norm_num [Nat.factorial] at h
    rw [show t^2*(k^2*(1+|v|)^2) = T^2 by unfold T; ring]
    linarith only [h]
  have U : t^2*Real.exp (-T) ≤ (2/k^2)*(1+v^2)⁻¹ := calc
    _ ≤ 2/(k^2*(1+|v|)^2) := R
    _ ≤ 2/(k^2*(1+v^2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith only [sq_abs v,abs_nonneg v]) (sq_nonneg k))
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hp : t^N = t^(N-2)*t^2 := by rw [← pow_add,Nat.sub_add_cancel hN]
  dsimp only
  calc
    _ ≤ t^N*Real.exp (-(W/2+k*(1+|v|))*t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg M) ht.le)) (pow_nonneg ht.le _)
    _ = (t^2*Real.exp (-T))*(t^(N-2)*Real.exp (-(W/2)*t)) := by
      rw [hp,show -(W/2+k*(1+|v|))*t = -(W/2)*t+(-T) by unfold T; ring,Real.exp_add]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right U (by positivity)).trans_eq ?_
      simp only [mul_assoc,k]

noncomputable def gammaLinearMajorant (N : ℕ) (W a M : ℝ) (p : ℝ×ℝ) : ℝ :=
  let k := min (W/2) a
  (M*(2/k^2))*((1+p.1^2)⁻¹*(p.2^(N-2)*Real.exp (-(W/2)*p.2)))

theorem gammaLinearMajorant_integrable (N : ℕ) {W : ℝ} (hW : 0 < W) (a M : ℝ) (S : Set ℝ) :
    Integrable (gammaLinearMajorant N W a M) ((volume.restrict S).prod (volume.restrict (Ioi 0))) := by
  have I : Integrable (fun t : ℝ => t^(N-2)*Real.exp (-(W/2)*t)) (volume.restrict (Ioi 0)) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      (GammaLaplace.gamma_majorant (m := ((N-2:ℕ):ℝ)+1) (by positivity) (half_pos hW))
  have X : Integrable (fun v : ℝ => (1+v^2)⁻¹) (volume.restrict S) :=
    integrable_inv_one_add_sq.integrableOn
  exact (X.mul_prod I).const_mul _

theorem gammaLinearMajorant_le {N : ℕ} (hN : 2 ≤ N) {W a M : ℝ}
    (hW : 0 < W) (ha : 0 < a) (hM : 0 ≤ M) {p : ℝ×ℝ} (ht : 0 < p.2) :
    M*(p.2^N*Real.exp (-(W+a*|p.1|)*p.2)) ≤ gammaLinearMajorant N W a M p := by
  unfold gammaLinearMajorant
  dsimp only
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (gamma_linear_damping_le hN hW ha ht p.1) hM

/-- A common radial Gamma power and real-linear growth in the other
coordinate suffice for Fubini's theorem. -/
theorem integrable_of_gamma_damping {F : ℝ×ℝ → ℂ} {S : Set ℝ} {N : ℕ}
    (hN : 2 ≤ N) {W a M : ℝ} (hW : 0 < W) (ha : 0 < a) (hM : 0 ≤ M)
    (hm : AEStronglyMeasurable F ((volume.restrict S).prod (volume.restrict (Ioi 0))))
    (hb : ∀ᵐ p ∂((volume.restrict S).prod (volume.restrict (Ioi 0))),
      ‖F p‖ ≤ M*(p.2^N*Real.exp (-(W+a*|p.1|)*p.2))) :
    Integrable F ((volume.restrict S).prod (volume.restrict (Ioi 0))) := by
  have snd : Tendsto Prod.snd
      (ae ((volume.restrict S).prod (volume.restrict (Ioi (0:ℝ)))))
      (ae (volume.restrict (Ioi (0:ℝ)))) :=
    QuasiMeasurePreserving.tendsto_ae Measure.quasiMeasurePreserving_snd
  have T : ∀ᵐ p ∂((volume.restrict S).prod (volume.restrict (Ioi (0:ℝ)))), 0 < p.2 :=
    snd.eventually (ae_restrict_mem measurableSet_Ioi)
  apply (gammaLinearMajorant_integrable N hW a M S).mono' hm
  filter_upwards [T,hb] with p ht hb'
  exact hb'.trans (gammaLinearMajorant_le hN hW ha hM ht)

end GLZ
