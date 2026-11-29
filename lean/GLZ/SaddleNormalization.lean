module

public import GLZ.SaddleUnitRateRepresentation
public import GLZ.SaddleReflectionFactor
public import GLZ.BinetArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Removing the common complex carrier leaves only the normalized
saddle Jacobian, amplitude, and integer power of the radial rate. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set GLZ.Binet

theorem saddleUnitRatePhase_arg_mem {W β Δ t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hΔ : 0 ≤ Δ) (ht : 0 ≤ t) :
    (saddleUnitRatePhase W β Δ t).arg ∈ Ioo (0:ℝ) (Real.pi/2) := by
  let V := saddleUnitRatePhase W β Δ t
  have i : 0 < V.im := by unfold V; rw [saddleUnitRatePhase_im]; positivity
  have r : 0 < V.re := by
    unfold V
    rw [saddleUnitRatePhase,add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,saddleValue_re]
    exact add_pos_of_pos_of_nonneg (mul_pos (realPart_pos hβ) (by positivity)) hΔ
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr i.le) ?_,arg_lt_pi_div_two_iff.mpr (Or.inl r)⟩
  intro e
  exact i.ne' (arg_eq_zero_iff.mp e.symm).2

theorem saddleLaplaceScale_angularBinetPoint {C : ℂ} (hC : C ≠ 0) (b q : ℝ) :
    (b:ℂ)*(saddleLaplaceScale C*(q:ℂ)) = angularBinetPoint (b*q/‖C‖) (Real.pi/2-C.arg) := by
  rw [saddleLaplaceScale_arg hC,angularBinetPoint,ofReal_div,ofReal_mul,ofReal_sub]
  rw [sub_mul,Complex.exp_sub,show Complex.exp (((Real.pi/2:ℝ):ℂ)*I) = I by
    push_cast
    exact Complex.exp_pi_div_two_mul_I,
    div_eq_mul_inv I,← Complex.exp_neg,neg_mul]
  ring

theorem saddleCoupledFactor_eq {W β Δ b q t : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    (hb : 0 < b) (ht : 0 ≤ t) :
    let C := saddleValue W β
    let q₀ := b*q/‖C‖
    saddleCoupledFactor W β Δ q t = saddleReflectionFactor C.arg ((Δ/b)*(q₀/(1+t))) := by
  let C := saddleValue W β
  have lp : 0 < ‖C‖ := saddleValue_norm_pos W hβ
  have cn : C ≠ 0 := norm_pos_iff.mp lp
  have tn : ((1+t:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity : 0 < 1+t).ne'
  have e : C⁻¹ = ((‖C‖:ℂ)⁻¹)*Complex.exp (-(C.arg:ℂ)*I) := by
    have E := saddleLaplaceScale_arg cn
    unfold saddleLaplaceScale at E
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc] at E
    exact (mul_left_cancel₀ I_ne_zero E).trans (mul_comm _ _)
  unfold saddleCoupledFactor saddleReflectionFactor reflectedRay
  rw [saddleUnitRatePhase_unshifted]
  congr 2
  change -((Δ:ℂ)/(C*((1+t:ℝ):ℂ)))*(q:ℂ) =
    -(((Δ/b*(b*q/‖C‖/(1+t)):ℝ):ℂ)*Complex.exp (-(C.arg:ℂ)*I))
  simp only [ofReal_mul,ofReal_inv,div_eq_mul_inv,mul_inv_rev,e]
  field_simp [ofReal_ne_zero.mpr hb.ne',ofReal_ne_zero.mpr lp.ne',tn] <;> ring

noncomputable def saddlePairScale (W β : ℝ) : ℂ := (β:ℂ)*saddleRayRoot W β

theorem saddlePairScale_norm {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ‖saddlePairScale W β‖ = β*Real.sqrt (‖saddleValue W β‖/(β^2*Real.sin β)) := by
  rw [saddlePairScale,saddleRayRoot,norm_mul,norm_mul,norm_real,norm_real,
    Real.norm_of_nonneg hβ.1.le,Real.norm_of_nonneg (Real.sqrt_nonneg _),norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]

theorem saddlePairScale_ne {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : saddlePairScale W β ≠ 0 := by
  apply norm_pos_iff.mp
  rw [saddlePairScale_norm hβ]
  have s := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  exact mul_pos hβ.1 (Real.sqrt_pos_of_pos (div_pos (saddleValue_norm_pos W hβ) (mul_pos (pow_pos hβ.1 _) s)))

noncomputable def saddleMomentCarrier (W β : ℝ) (N : ℕ) : ℂ :=
  (saddleLaplaceScale (saddleValue W β))^(N+1)*saddlePairScale W β

theorem saddleMomentCarrier_probe {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {N j : ℕ} (hj : j ≤ N/2) (hθ : (saddleValue W β).arg = saddleTarget N j) :
    let C := saddleValue W β
    saddleMomentCarrier W β N =
      ((‖saddlePairScale W β‖/‖C‖^(N+1):ℝ):ℂ)*((-1:ℂ)^j*I) := by
  let C := saddleValue W β
  have lp : 0 < ‖C‖ := saddleValue_norm_pos W hβ
  have cn : C ≠ 0 := norm_pos_iff.mp lp
  have e := saddleLaplaceScale_probe_carrier cn hj hθ
  let d := Real.sqrt (‖C‖/(β^2*Real.sin β))
  have jScale : saddlePairScale W β = (β:ℂ)*(d:ℂ)*Complex.exp (((C.arg/2:ℝ):ℂ)*I) := by
    unfold saddlePairScale saddleRayRoot
    change (β:ℂ)*((d:ℂ)*Complex.exp (((C.arg/2:ℝ):ℂ)*I)) = _
    ring
  change saddleMomentCarrier W β N = ((‖saddlePairScale W β‖/‖C‖^(N+1):ℝ):ℂ)*((-1:ℂ)^j*I)
  rw [saddleMomentCarrier,saddlePairScale_norm hβ,jScale]
  change (saddleLaplaceScale C)^(N+1)*((β:ℂ)*(d:ℂ)*Complex.exp (((C.arg/2:ℝ):ℂ)*I)) =
    ((β*d/‖C‖^(N+1):ℝ):ℂ)*((-1:ℂ)^j*I)
  rw [show ((β*d/‖C‖^(N+1):ℝ):ℂ) = (β:ℂ)*(d:ℂ)/((‖C‖:ℂ)^(N+1)) by push_cast <;> rfl]
  calc
    _ = ((β:ℂ)*(d:ℂ))*
      (Complex.exp (((C.arg/2:ℝ):ℂ)*I)*(saddleLaplaceScale C)^(N+1)) := by ring
    _ = _ := by rw [e]; ring

noncomputable def saddleNormalizedJacobian {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (t : ℝ) : ℂ :=
  saddlePairSlope hW hβ t/saddlePairScale W β

noncomputable def saddleNormalizedDensity (A B b Δ : ℝ) (N : ℕ) {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (q t : ℝ) : ℂ :=
  let z := saddleLaplaceScale (saddleUnitRatePhase W β Δ t)
  (z/saddleLaplaceScale (saddleValue W β))^(N+1)*
    reflectionAmplitude A B b (z*(q:ℂ))*saddleNormalizedJacobian hW hβ t

theorem saddleUnitRateDensity_factor (A B b Δ : ℝ) (N : ℕ) {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (q t : ℝ) :
    saddleUnitRateDensity A B b Δ N hW hβ q t =
      ((q:ℂ)^N*Complex.exp (-(q:ℂ))*saddleMomentCarrier W β N)*
      saddleNormalizedDensity A B b Δ N hW hβ q t := by
  have z : saddleLaplaceScale (saddleValue W β) ≠ 0 :=
    div_ne_zero I_ne_zero (norm_pos_iff.mp (saddleValue_norm_pos W hβ))
  unfold saddleUnitRateDensity saddleMomentCarrier saddleNormalizedDensity saddleNormalizedJacobian
  dsimp only
  rw [div_pow]
  field_simp [z,saddlePairScale_ne hβ] <;> ring

private theorem saddleLambda_cut_exact {W β m : ℝ} (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleLambda W m β/(4*m) = (β^2*Real.sin β)/(4*‖saddleValue W β‖) := by
  have l := saddleValue_norm_pos W hβ
  unfold saddleLambda
  field_simp [hm.ne',l.ne'] <;> ring

theorem saddleNormalizedJacobian_local {W β m t : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t)
    (hc : t ≤ saddleLambda W m β/(4*m)) :
    let p := saddleRayLocalCoord W β t
    let E := (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1
    saddleNormalizedJacobian hW hβ t = ((t^(-(1/2):ℝ):ℝ):ℂ)*(1+E) ∧
      ‖E‖ ≤ (8*m/saddleLambda W m β)*t ∧ ‖E‖ ≤ 2 := by
  let p := saddleRayLocalCoord W β t
  let L := ‖saddleValue W β‖
  let B := β^2*Real.sin β
  let E := (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1
  have lp : 0 < L := saddleValue_norm_pos W hβ
  have s := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have bp : 0 < B := mul_pos (pow_pos hβ.1 _) s
  have hp : ‖p‖ ≤ 1/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show ‖p‖^2 = (L/B)*t from saddleRayLocalCoord_norm_sq hβ ht.le]
    have h := mul_le_mul_of_nonneg_left (hc.trans_eq (saddleLambda_cut_exact hm hβ)) (by positivity : 0 ≤ L/B)
    change L/B*t ≤ L/B*(B/(4*L)) at h
    exact h.trans_eq (by field_simp [lp.ne',bp.ne'] <;> ring)
  refine ⟨?_,saddleRayJacobian_local_error hW hm hβ ht hc,?_⟩
  · have J : saddlePairSlope hW hβ t = saddlePairScale W β*(Real.sqrt t:ℂ)⁻¹*(1+E) := by
      rw [saddlePairSlope,saddleRayJacobian_local hW hβ ht hp]
      unfold E saddlePairScale
      ring
    rw [saddleNormalizedJacobian,J,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow,ofReal_inv]
    field_simp [saddlePairScale_ne hβ] <;> ring
  · change ‖E‖ ≤ 2
    have H := saddleInverse_pair_error hβ hp
    have Q := pow_le_pow_left₀ (norm_nonneg p) hp 2
    linarith only [H,Q]

theorem norm_saddleNormalizedJacobian_tail {W β m t : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t)
    (hc : saddleLambda W m β/(4*m) ≤ t) :
    ‖saddleNormalizedJacobian hW hβ t‖ ≤ 62*Real.sqrt (m/saddleLambda W m β) := by
  let L := ‖saddleValue W β‖
  let B := β^2*Real.sin β
  let R := Real.sqrt (L/B)
  have lp : 0 < L := saddleValue_norm_pos W hβ
  have s := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have bp : 0 < B := mul_pos (pow_pos hβ.1 _) s
  have rp : 0 < R := Real.sqrt_pos.mpr (div_pos lp bp)
  have r₂ : R^2 = L/B := Real.sq_sqrt (div_pos lp bp).le
  have cut : B ≤ 4*L*t := by
    rw [saddleLambda_cut_exact hm hβ] at hc
    simpa only [mul_comm t] using (div_le_iff₀ (by positivity : 0 < 4*L)).mp hc
  have b : L/β^2 ≤ (β*R)*R := calc
    _ = Real.sin β*R^2 := by rw [r₂]; unfold B; field_simp [hβ.1.ne',s.ne'] <;> ring
    _ ≤ β*R^2 := mul_le_mul_of_nonneg_right (Real.sin_le hβ.1.le) (sq_nonneg _)
    _ = _ := by ring
  have j := saddleRayJacobian_tail hW hβ ht cut
  change ‖saddlePairSlope hW hβ t‖ ≤ 62*L/β^2 at j
  have S : m/saddleLambda W m β = L/B := by
    unfold saddleLambda L B
    field_simp [hm.ne',lp.ne',hβ.1.ne',s.ne'] <;> ring
  rw [saddleNormalizedJacobian,norm_div,saddlePairScale_norm hβ,S]
  change _/(β*R) ≤ 62*R
  apply (div_le_iff₀ (mul_pos hβ.1 rp)).mpr
  calc
    _ ≤ 62*(L/β^2) := j.trans_eq (by ring)
    _ ≤ 62*((β*R)*R) := mul_le_mul_of_nonneg_left b (by norm_num)
    _ = _ := by ring

theorem norm_saddleNormalizedJacobian_le {W β m t : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t) :
    ‖saddleNormalizedJacobian hW hβ t‖ ≤
      3*t^(-(1/2):ℝ)+62*Real.sqrt (m/saddleLambda W m β) := by
  rcases le_total t (saddleLambda W m β/(4*m)) with h | h
  · obtain ⟨e,_,B⟩ := saddleNormalizedJacobian_local hW hm hβ ht h
    let p := saddleRayLocalCoord W β t
    let E := (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1
    change saddleNormalizedJacobian hW hβ t = ((t^(-(1/2):ℝ):ℝ):ℂ)*(1+E) at e
    change ‖E‖ ≤ 2 at B
    rw [e,norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    have A : ‖(1:ℂ)+E‖ ≤ 3 := by
      have Q := norm_add_le (1:ℂ) E
      rw [norm_one] at Q
      linarith only [Q,B]
    exact (mul_le_mul_of_nonneg_left A (Real.rpow_nonneg ht.le _)).trans (by
      nlinarith only [Real.sqrt_nonneg (m/saddleLambda W m β)])
  · exact (norm_saddleNormalizedJacobian_tail hW hm hβ ht h).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)))

end GLZ.PositivePhase
