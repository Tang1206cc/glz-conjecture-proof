module

public import GLZ.SaddleContourDeform
public import GLZ.SaddleRayTail
public import GLZ.GammaRadialTail

/-! An integrable endpoint bound for the exact saddle Jacobian. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter GLZ.GammaExpectation

theorem saddlePairSlope_envelope {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t > 0, ‖saddlePairSlope hW hβ t‖ ≤ M*(1+t^(-(1/2):ℝ)) := by
  let C := saddleValue W β
  let B := β^2*Real.sin β
  let T := B/(4*‖C‖)
  let k := (β:ℂ)*saddleRayRoot W β
  let a := 3*‖k‖
  let b := 62*‖C‖/β^2
  let M := a+b
  have cp : 0 < ‖C‖ := saddleValue_norm_pos W hβ
  have sp : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have bp : 0 < B := mul_pos (pow_pos hβ.1 2) sp
  have A : 0 ≤ a := by unfold a; positivity
  have Q : 0 ≤ b := by unfold b; positivity
  refine ⟨M,add_nonneg A Q,?_⟩
  intro t ht
  let p := saddleRayLocalCoord W β t
  have f : 0 ≤ t^(-(1/2):ℝ) := Real.rpow_nonneg ht.le _
  rcases le_or_gt t T with h | h
  · have p₀ : ‖p‖ ≤ 1/2 := by
      apply (sq_le_sq₀ (norm_nonneg p) (by norm_num)).mp
      rw [show ‖p‖^2 = (‖C‖/B)*t from saddleRayLocalCoord_norm_sq hβ ht.le]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
      unfold T
      field_simp [cp.ne',bp.ne'] <;> ring
    let E := (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2
    have E₀ : ‖E‖ ≤ 3 := by
      have e := saddleInverse_pair_error hβ p₀
      have b := pow_le_pow_left₀ (norm_nonneg p) p₀ 2
      have t := norm_add_le (E-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at t
      change ‖E-1‖ ≤ 8*‖p‖^2 at e
      linarith only [e,b,t]
    have eq : saddlePairSlope hW hβ t = k*(Real.sqrt t:ℂ)⁻¹*E :=
      saddleRayJacobian_local hW hβ ht p₀
    rw [eq,norm_mul,norm_mul,norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow,← Real.rpow_neg ht.le]
    exact (mul_le_mul_of_nonneg_left E₀ (by positivity)).trans (by
      unfold M a
      nlinarith only [A,Q,f,mul_nonneg Q f])
  · have cut : B ≤ 4*‖C‖*t := ((div_le_iff₀ (by positivity)).mp h.le).trans_eq (mul_comm _ _)
    have e := saddleRayJacobian_tail hW hβ ht cut
    change ‖saddlePairSlope hW hβ t‖ ≤ b at e
    refine e.trans ?_
    unfold M
    nlinarith only [A,Q,f,mul_nonneg A f,mul_nonneg Q f]

theorem saddleContourRayDensity_integrable {W β q : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q) :
    IntegrableOn (saddleContourRayDensity hW hβ q) (Ioi 0) := by
  let a := q*W
  obtain ⟨M,M₀,M₁⟩ := saddlePairSlope_envelope hW hβ
  have ap : 0 < a := mul_pos hq hW
  let G (t : ℝ) := M*(gammaRadialWeight 1 a t+gammaRadialWeight (1/2) a t)
  have i : IntegrableOn G (Ioi 0) := ((gammaRadialWeight_integrable zero_lt_one ap).add
    (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) ap)).const_mul _
  have cJ : ContinuousOn (saddlePairSlope hW hβ) (Ioi 0) :=
    (saddleRayPoint_deriv_continuousOn hW hβ true).sub (saddleRayPoint_deriv_continuousOn hW hβ false)
  have c : ContinuousOn (saddleContourRayDensity hW hβ q) (Ioi 0) := by
    unfold saddleContourRayDensity
    apply ContinuousOn.mul (Continuous.continuousOn ?_) cJ
    fun_prop
  apply i.mono' (c.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have tp : 0 < t := ht
  have e : ‖Complex.exp (I*(q:ℂ)*(saddleValue W β)*((1+t:ℝ):ℂ))‖ = Real.exp (-a*(1+t)) := by
    rw [mul_assoc (I*(q:ℂ)),← saddleRayPoint_exact hW hβ true tp]
    unfold a
    rw [← saddleContourExponential,norm_saddleContourExponential,saddleRayPoint_exact hW hβ true tp,
      mul_im,saddleValue_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    congr 1
    ring
  unfold saddleContourRayDensity
  rw [norm_mul,e]
  have b : Real.exp (-a*(1+t)) ≤ Real.exp (-a*t) := by
    apply Real.exp_le_exp.mpr
    linarith only [ap]
  have d := mul_le_mul b (M₁ t tp) (norm_nonneg _) (Real.exp_pos _).le
  refine d.trans_eq ?_
  unfold G gammaRadialWeight
  rw [sub_self,Real.rpow_zero,one_mul,show (1/2-1:ℝ) = -(1/2) by norm_num]
  ring

end GLZ.PositivePhase
