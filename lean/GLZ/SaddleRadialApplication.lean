module

public import GLZ.SaddleNormalization
public import GLZ.SaddleAmplitudeComparison
public import GLZ.SaddleReflectedProjection

/-! The normalized saddle densities satisfy the hypotheses of the
main and reflected radial projection estimates. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.Binet GLZ.GammaExpectation

private theorem saddleLaplace_nonzero {C : ℂ} (hC : C ≠ 0) : saddleLaplaceScale C ≠ 0 :=
  div_ne_zero I_ne_zero hC

private theorem saddleUnshiftedAmplitude {A B b Δ W β q t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hΔ : 0 < Δ) (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q) (ht : 0 < t) (N : ℕ) :
    let C := saddleValue W β
    let θ := C.arg
    let q₀ := b*q/‖C‖
    saddleNormalizedDensity A B b 0 N hW hβ q t*
      (if θ ≤ Real.pi/4 then saddleCoupledFactor W β Δ q t else 1) =
      (((1+t)^(-((N:ℝ)+1)):ℝ):ℂ)*
        saddleAmplitude A B θ (Δ/b) (q₀/(1+t))*saddleNormalizedJacobian hW hβ t := by
  let C := saddleValue W β
  let V := saddleUnitRatePhase W β 0 t
  let x : ℝ := 1+t
  let L := ‖C‖
  let θ := C.arg
  let q₀ := b*q/L
  have xp : 0 < x := by unfold x; positivity
  have lp : 0 < L := saddleValue_norm_pos W hβ
  have cn : C ≠ 0 := norm_pos_iff.mp lp
  have xn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr xp.ne'
  have p : V = C*(x:ℂ) := saddleUnitRatePhase_unshifted W β t
  have vp : V ≠ 0 := by rw [p]; exact mul_ne_zero cn xn
  have mag : ‖V‖ = L*x := by rw [p,norm_mul,norm_real,Real.norm_of_nonneg xp.le]
  have arg : V.arg = θ := by rw [p,arg_mul_real xp]
  have hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2) := arg ▸ saddleUnitRatePhase_arg_mem hW hβ le_rfl ht.le
  have rate : saddleLaplaceScale V/saddleLaplaceScale C = ((x⁻¹:ℝ):ℂ) := by
    rw [p,saddleLaplaceScale_mul_real,ofReal_inv]
    field_simp [saddleLaplace_nonzero cn,xn] <;> ring
  have power : (saddleLaplaceScale V/saddleLaplaceScale C)^(N+1) = ((x^(-((N:ℝ)+1)):ℝ):ℂ) := by
    rw [rate,← ofReal_pow,Real.rpow_neg xp.le,inv_pow,
      show (N:ℝ)+1 = ((N+1:ℕ):ℝ) by push_cast <;> rfl,Real.rpow_natCast]
  have rad : b*q/‖V‖ = q₀/x := by rw [mag]; unfold q₀; ring
  have ampl : reflectionAmplitude A B b (saddleLaplaceScale V*(q:ℂ)) =
      scaleStirling A B (angularBinetPoint (q₀/x) (Real.pi/2-θ)) := by
    rw [reflectionAmplitude,saddleLaplaceScale_angularBinetPoint vp,rad,arg]
  change (saddleLaplaceScale V/saddleLaplaceScale C)^(N+1)*
    reflectionAmplitude A B b (saddleLaplaceScale V*(q:ℂ))*saddleNormalizedJacobian hW hβ t*
      (if θ ≤ Real.pi/4 then saddleCoupledFactor W β Δ q t else 1) = _
  rw [power,ampl,saddleAmplitude_eq hA hB hθ (div_pos hΔ hb) (div_pos (div_pos (mul_pos hb hq) lp) xp),
    saddleCoupledFactor_eq hβ hb ht.le]
  ring

theorem saddleUnshiftedRadial_projection {A B b Δ W β q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hΔ : 0 < Δ) (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q) {N : ℕ} (hN : 400 ≤ N)
    (hL : 23 ≤ saddleLambda W ((N:ℝ)+1) β) :
    let C := saddleValue W β
    let θ := C.arg
    let q₀ := b*q/‖C‖
    let A₀ := ‖saddleAmplitude A B θ (Δ/b) q₀‖
    let F (t : ℝ) := saddleNormalizedDensity A B b 0 N hW hβ q t*
      (if θ ≤ Real.pi/4 then saddleCoupledFactor W β Δ q t else 1)
    IntegrableOn F (Ioi 0) →
      (1/50)*A₀*gammaRadialMass (1/2) ((N:ℝ)+1) ≤ (∫ t in Ioi (0:ℝ), F t).re := by
  let C := saddleValue W β
  let θ := C.arg
  let q₀ := b*q/‖C‖
  let m : ℝ := (N:ℝ)+1
  let Λ := saddleLambda W m β
  let F (t : ℝ) := saddleNormalizedDensity A B b 0 N hW hβ q t*
    (if θ ≤ Real.pi/4 then saddleCoupledFactor W β Δ q t else 1)
  let D (t : ℝ) := saddleAmplitude A B θ (Δ/b) (q₀/(1+t))
  let A₀ := ‖saddleAmplitude A B θ (Δ/b) q₀‖
  let E (t : ℝ) := let p := saddleRayLocalCoord W β t
    (deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1
  have hm : (401:ℝ) ≤ m := by unfold m; exact_mod_cast (show 401 ≤ N+1 by omega)
  have mp : 0 < m := by linarith only [hm]
  have hp : 0 < q₀ := div_pos (mul_pos hb hq) (saddleValue_norm_pos W hβ)
  have hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2) := by
    simpa only [saddleUnitRatePhase_unshifted,add_zero,ofReal_one,mul_one,θ,C] using
      (saddleUnitRatePhase_arg_mem (Δ := 0) (t := 0) hW hβ le_rfl le_rfl)
  have a : 0 < A₀ := norm_pos_iff.mpr (saddleAmplitude_nonzero A B θ (Δ/b) q₀)
  change IntegrableOn F (Ioi 0) → _
  intro iF
  apply saddleRadial_projection (F := F) (A := D) (E := E) hm hL (saddleLambda_cut_le mp hβ) a iF
  · intro t ht
    have e := (saddleNormalizedJacobian_local hW mp hβ ht.1 ht.2).1
    have eq := saddleUnshiftedAmplitude hA hB hb hΔ hW hβ hq ht.1 N
    change F t = (((1+t)^(-m):ℝ):ℂ)*D t*saddleNormalizedJacobian hW hβ t at eq
    rw [eq,e,ofReal_mul]
    ring
  · intro t ht
    have h := (saddleAmplitude_scale hA hB hθ (div_pos hΔ hb) hp ht.1.le).2
    change (3/8)*(A₀/(1+t)^3) ≤ (D t).re at h
    have p : 0 ≤ 1+t := by have a := ht.1; positivity
    rw [Real.rpow_neg p,show (1+t)^(3:ℝ) = (1+t)^(3:ℕ) from Real.rpow_natCast _ 3]
    simpa only [div_eq_mul_inv,mul_assoc] using h
  · intro t ht
    exact (saddleAmplitude_scale hA hB hθ (div_pos hΔ hb) hp ht.1.le).1
  · intro t ht
    exact (saddleNormalizedJacobian_local hW mp hβ ht.1 ht.2).2.1
  · intro t ht
    have tp : 0 < t := (show 0 ≤ Λ/(4*m) by have L := hL; positivity).trans_lt ht
    have x : 0 < 1+t := by positivity
    have h := norm_saddleNormalizedJacobian_tail hW mp hβ tp ht.le
    have z := (saddleAmplitude_scale hA hB hθ (div_pos hΔ hb) hp tp.le).1
    have eq := saddleUnshiftedAmplitude hA hB hb hΔ hW hβ hq tp N
    change F t = (((1+t)^(-m):ℝ):ℂ)*D t*saddleNormalizedJacobian hW hβ t at eq
    rw [eq,norm_mul,norm_mul,Complex.norm_of_nonneg (Real.rpow_nonneg x.le _)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left z (Real.rpow_nonneg x.le _)) h (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show 3-m = -m+3 by ring,Real.rpow_add x,show (1+t)^(3:ℝ) = (1+t)^(3:ℕ) from Real.rpow_natCast _ 3]
    ring

theorem saddleReflectedRadial_projection {A B b Δ W β q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hΔ : Real.pi/2 ≤ Δ) (hW : 0 < W)
    (hWU : W ≤ 2) (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q) {N : ℕ} (hN : 400 ≤ N)
    (hL : 23 ≤ saddleLambda W ((N:ℝ)+1) β) (hθ₀ : Real.pi/4 < (saddleValue W β).arg) :
    let C := saddleValue W β
    let q₀ := b*q/‖C‖
    let A₀ := ‖saddleAmplitude A B C.arg (Δ/b) q₀‖
    let F := saddleNormalizedDensity A B b Δ N hW hβ q
    IntegrableOn F (Ioi 0) →
      ‖∫ t in Ioi (0:ℝ), F t‖ ≤ (1/1000)*A₀*gammaRadialMass (1/2) ((N:ℝ)+1) := by
  let C := saddleValue W β
  let q₀ := b*q/‖C‖
  let m : ℝ := (N:ℝ)+1
  let Λ := saddleLambda W m β
  let A₀ := ‖saddleAmplitude A B C.arg (Δ/b) q₀‖
  let F := saddleNormalizedDensity A B b Δ N hW hβ q
  let V := saddleUnitRatePhase W β Δ
  let u (t : ℝ) := ‖V t‖/‖C‖
  have lp : 0 < ‖C‖ := saddleValue_norm_pos W hβ
  have hm : (401:ℝ) ≤ m := by unfold m; exact_mod_cast (show 401 ≤ N+1 by omega)
  have mp : 0 < m := by linarith only [hm]
  have Δp := Real.pi_div_two_pos.trans_le hΔ
  have qp : 0 < q₀ := div_pos (mul_pos hb hq) lp
  have hθ : C.arg ∈ Ioo (0:ℝ) (Real.pi/2) := by
    simpa only [saddleUnitRatePhase_unshifted,add_zero,ofReal_one,mul_one,C] using
      (saddleUnitRatePhase_arg_mem (Δ := 0) (t := 0) hW hβ le_rfl le_rfl)
  have δ : Real.pi/2-C.arg ∈ Ioo (0:ℝ) (Real.pi/2) := ⟨sub_pos.mpr hθ.2,by linarith only [hθ.1]⟩
  have gap (t : ℝ) (ht : 0 < t) : max (1+t) (11/10) ≤ u t :=
    saddle_reflectedNorm_bounds hW hWU hβ hΔ ht.le
  change IntegrableOn F (Ioi 0) → _
  intro iF
  apply saddleReflected_projection hm hL (norm_nonneg _) iF gap
  intro t ht
  have vu : 1 ≤ u t := (by norm_num : (1:ℝ) ≤ 11/10).trans ((le_max_right _ _).trans (gap t ht))
  have piV : 0 < (V t).im := by unfold V; rw [saddleUnitRatePhase_im]; positivity
  have vn : V t ≠ 0 := fun e => piV.ne' (by rw [e,zero_im])
  have vp : 0 < ‖V t‖ := norm_pos_iff.mpr vn
  have hv := saddleUnitRatePhase_arg_mem hW hβ Δp.le ht.le
  have ε : Real.pi/2-(V t).arg ∈ Ioo (0:ℝ) (Real.pi/2) := ⟨sub_pos.mpr hv.2,by linarith only [hv.1]⟩
  have rate : ‖saddleLaplaceScale (V t)/saddleLaplaceScale C‖^(N+1) = (u t)^(-m) := by
    rw [norm_div,norm_saddleLaplaceScale,norm_saddleLaplaceScale,Real.rpow_neg (by positivity : 0 ≤ u t),
      show m = ((N+1:ℕ):ℝ) by simp [m],Real.rpow_natCast,← inv_pow]
    congr 1
    unfold u
    field_simp [lp.ne',vp.ne']
  have amp : ‖reflectionAmplitude A B b (saddleLaplaceScale (V t)*(q:ℂ))‖ ≤ 100*(u t)*A₀ := by
    have E : b*q/‖V t‖ = q₀/(u t) := by unfold q₀ u; field_simp [lp.ne',vp.ne']
    rw [reflectionAmplitude,saddleLaplaceScale_angularBinetPoint vn,E]
    unfold A₀
    rw [saddleAmplitude_eq hA hB hθ (div_pos Δp hb) qp,if_neg (not_le_of_gt hθ₀),mul_one]
    exact norm_scaleStirling_reflected_relative hA hB qp vu δ ε
  have jac := norm_saddleNormalizedJacobian_le hW mp hβ ht
  have U : 0 ≤ (u t)^(-m) := Real.rpow_nonneg (zero_le_one.trans vu) _
  unfold F saddleNormalizedDensity
  rw [norm_mul,norm_mul,norm_pow,rate]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left amp U) jac (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 1-m = -m+1 by ring,Real.rpow_add (zero_lt_one.trans_le vu),Real.rpow_one]
  ring

end GLZ.PositivePhase
