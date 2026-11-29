module

public import GLZ.SaddleRayBranches
public import GLZ.SaddleJacobianBound
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The analytic local inverse describes the actual two saddle contours.
Its even Jacobian error gives the normalized estimate at the endpoint. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter
open scoped Topology

private theorem saddleRayArg_mem {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : (saddleValue W β).arg ∈ Ioo (0:ℝ) (Real.pi/2) := by
  have r : 0 < (saddleValue W β).re := (saddleValue_re W β).symm ▸ realPart_pos hβ
  have w : 0 < (saddleValue W β).im := (saddleValue_im W β).symm ▸ hW
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr w.le) ?_,arg_lt_pi_div_two_iff.mpr (Or.inl r)⟩
  intro e
  exact w.ne' (arg_eq_zero_iff.mp e.symm).2

private theorem saddleSine_pos {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : 0 < Real.sin β :=
  Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])

noncomputable def saddleRayRoot (W β : ℝ) : ℂ :=
  (Real.sqrt (‖saddleValue W β‖/(β^2*Real.sin β)):ℂ)*
    Complex.exp ((((saddleValue W β).arg/2:ℝ):ℂ)*I)

theorem saddleRayRoot_sq {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleRayRoot W β^2 = saddleValue W β/((β^2*Real.sin β:ℝ):ℂ) := by
  let C := saddleValue W β
  let B := β^2*Real.sin β
  have bp : 0 < B := mul_pos (pow_pos hβ.1 2) (saddleSine_pos hβ)
  have z := saddleValue_norm_pos W hβ
  unfold saddleRayRoot
  change ((Real.sqrt (‖C‖/B):ℂ)*Complex.exp (((C.arg/2:ℝ):ℂ)*I))^2 = _
  rw [mul_pow,← ofReal_pow,Real.sq_sqrt (div_nonneg z.le bp.le),← Complex.exp_nat_mul,
    show ((2:ℕ):ℂ)*(((C.arg/2:ℝ):ℂ)*I) = (C.arg:ℂ)*I by push_cast; ring,
    ofReal_div,div_mul_eq_mul_div,norm_mul_exp_arg_mul_I]

noncomputable def saddleRayLocalCoord (W β t : ℝ) : ℂ := saddleRayRoot W β*(Real.sqrt t:ℂ)

private theorem saddleRayRoot_norm {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    ‖saddleRayRoot W β‖ = Real.sqrt (‖saddleValue W β‖/(β^2*Real.sin β)) := by
  unfold saddleRayRoot
  rw [norm_mul,norm_exp,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp only [mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,Real.exp_zero,mul_one]

theorem saddleRayLocalCoord_norm_sq {W β t : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 ≤ t) :
    ‖saddleRayLocalCoord W β t‖^2 = (‖saddleValue W β‖/(β^2*Real.sin β))*t := by
  have p : 0 < β^2*Real.sin β := mul_pos (pow_pos hβ.1 2) (saddleSine_pos hβ)
  unfold saddleRayLocalCoord
  rw [norm_mul,saddleRayRoot_norm hβ,Complex.norm_of_nonneg (Real.sqrt_nonneg t),mul_pow,
    Real.sq_sqrt (div_nonneg (norm_nonneg _) p.le),Real.sq_sqrt ht]

private theorem saddleRayLocalCoord_half_re {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 ≤ t) :
    (1/2)*‖saddleRayLocalCoord W β t‖ ≤ (saddleRayLocalCoord W β t).re := by
  let C := saddleValue W β
  let k := Real.sqrt (‖C‖/(β^2*Real.sin β))
  let θ := C.arg/2
  obtain ⟨p,q⟩ := saddleRayArg_mem hW hβ
  have H : (1/2:ℝ) ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by dsimp [θ,C]; linarith only [p],by dsimp [θ,C]; linarith only [q,Real.pi_pos]⟩
      ⟨by positivity,by linarith only [Real.pi_pos]⟩
      (by dsimp [θ,C]; linarith only [q,Real.pi_pos])
  unfold saddleRayLocalCoord
  rw [norm_mul,saddleRayRoot_norm hβ,Complex.norm_of_nonneg (Real.sqrt_nonneg t),
    mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have E : (saddleRayRoot W β).re = k*Real.cos θ := by
    unfold saddleRayRoot k θ C
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,Complex.exp_re,Complex.exp_im,mul_im,
      I_re,I_im,mul_zero,mul_one,add_zero,Real.exp_zero,one_mul]
  rw [E]
  change (1/2)*(k*Real.sqrt t) ≤ (k*Real.cos θ)*Real.sqrt t
  simpa only [mul_left_comm (1/2:ℝ),mul_assoc] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)) (Real.sqrt_nonneg t)

private theorem saddleLocalInverse_relative_error {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 19/25) : ‖saddleLocalInverse β p-p‖ ≤ (3/10)*‖p‖ := by
  let w := saddleLocalInverse β p
  let S := saddleSquareRoot β w
  obtain ⟨hw,hc⟩ := saddleLocalInverse_spec hβ hp
  obtain ⟨R,U⟩ := saddleSquareRoot_bounds hβ hw.le
  change w*S = p at hc
  have N : (77/100)*‖w‖ ≤ ‖p‖ := by
    rw [← hc,norm_mul,mul_comm (77/100:ℝ)]
    exact mul_le_mul_of_nonneg_left (R.trans (re_le_norm S)) (norm_nonneg w)
  have E : w-p = w*(1-S) := by rw [← hc]; ring
  change ‖w-p‖ ≤ _
  rw [E,norm_mul,norm_sub_rev]
  have B := mul_le_mul_of_nonneg_left U (norm_nonneg w)
  linarith only [B,N,norm_nonneg w]

private noncomputable def saddleLocalRayPoint (W β : ℝ) (right : Bool) (t : ℝ) : ℂ :=
  (β:ℂ)*I+(β:ℂ)*saddleLocalInverse β (if right then saddleRayLocalCoord W β t else -saddleRayLocalCoord W β t)

private theorem saddleLocalRayPoint_eq {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t)
    (hp : ‖saddleRayLocalCoord W β t‖ ≤ 19/25) :
    saddleRayPoint hW hβ right t = saddleLocalRayPoint W β right t := by
  let p := saddleRayLocalCoord W β t
  let u := if right then p else -p
  let w := saddleLocalInverse β u
  let z := (β:ℂ)*I+(β:ℂ)*w
  let a := β^2*Real.sin β
  have ap : 0 < a := mul_pos (pow_pos hβ.1 2) (saddleSine_pos hβ)
  have an : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ap.ne'
  have P : ‖u‖ = ‖p‖ := by cases right <;> simp [u]
  have hh : ‖u‖ ≤ 19/25 := P.trans_le hp
  have w₀ := (saddleLocalInverse_spec hβ hh).1
  have Pn : 0 < ‖p‖ := by
    change 0 < ‖saddleRayLocalCoord W β t‖
    rw [saddleRayLocalCoord,norm_mul,saddleRayRoot_norm hβ,Complex.norm_of_nonneg (Real.sqrt_nonneg t)]
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (saddleValue_norm_pos W hβ) ap)) (Real.sqrt_pos.mpr ht)
  have p₀ := saddleRayLocalCoord_half_re hW hβ ht.le
  have b := (abs_re_le_norm (w-u)).trans (saddleLocalInverse_relative_error hβ hh)
  rw [sub_re,P,abs_le] at b
  have wz : (if right then 0 < w.re else w.re < 0) := by
    cases right
    · simp only [u,Bool.false_eq_true,if_false,neg_re] at b
      change w.re < 0
      linarith only [b.2,p₀,Pn]
    · simp only [u,if_true] at b
      change 0 < w.re
      linarith only [b.1,p₀,Pn]
  have s : u^2 = saddleValue W β*(t:ℂ)/(a:ℂ) := by
    have e : p^2 = saddleValue W β*(t:ℂ)/(a:ℂ) := by
      change (saddleRayLocalCoord W β t)^2 = _
      rw [saddleRayLocalCoord,mul_pow,← ofReal_pow,Real.sq_sqrt ht.le,saddleRayRoot_sq hβ]
      change saddleValue W β/(a:ℂ)*(t:ℂ) = _
      ring
    cases right <;> simpa only [u,Bool.false_eq_true,if_false,if_true,neg_sq] using e
  let v := β*w.re
  let δ := β+β*w.im
  have zd : z = (v:ℂ)+(δ:ℂ)*I := by
    unfold z v δ
    apply Complex.ext <;> simp [add_re,add_im,mul_re,mul_im] <;> ring
  have vsgn : if right then 0 < v else v < 0 := by
    cases right
    · exact mul_neg_of_pos_of_neg hβ.1 (show w.re < 0 from wz)
    · exact mul_pos hβ.1 (show 0 < w.re from wz)
  have δb : δ ∈ Ioo 0 Real.pi := by
    have B : |w.im| < 1 := (abs_im_le_norm w).trans_lt w₀
    have E := abs_lt.mp B
    refine ⟨?_,?_⟩
    · unfold δ
      linarith only [mul_lt_mul_of_pos_left E.1 hβ.1]
    · unfold δ
      linarith only [mul_lt_mul_of_pos_left E.2 hβ.1,hβ.2]
  have Q := saddleLocalInverse_quadratic (W := W) hβ hh
  change saddleParameter W (Real.cos β) z-saddleValue W β = (a:ℂ)*u^2 at Q
  rw [s] at Q
  have E : saddleParameter W (Real.cos β) z = saddleValue W β*((1+t:ℝ):ℂ) := by
    rw [ofReal_add,ofReal_one,mul_add,mul_one]
    have e : (a:ℂ)*(saddleValue W β*(t:ℂ)/(a:ℂ)) = saddleValue W β*(t:ℂ) := by
      field_simp [an] <;> ring
    rw [e] at Q
    exact sub_eq_iff_eq_add.mp Q |>.trans (add_comm _ _)
  change saddleRayPoint hW hβ right t = z
  rw [zd] at E ⊢
  exact saddleRayPoint_unique hW hβ right ht vsgn δb E

theorem saddleRayJacobian_local {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t)
    (hp : ‖saddleRayLocalCoord W β t‖ ≤ 1/2) :
    let p := saddleRayLocalCoord W β t
    deriv (saddleRayPoint hW hβ true) t-deriv (saddleRayPoint hW hβ false) t =
      ((β:ℂ)*saddleRayRoot W β)*(Real.sqrt t:ℂ)⁻¹ *
        ((deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2) := by
  let p := saddleRayLocalCoord W β
  let k := saddleRayRoot W β
  let C := (β:ℂ)*k
  have dP : HasDerivAt p (k*((1/(2*Real.sqrt t):ℝ):ℂ)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp).const_mul k
  have P : ‖p t‖ < 19/25 := hp.trans_lt (by norm_num)
  have N : ‖-p t‖ < 19/25 := by simpa only [norm_neg] using P
  have iP := (saddleLocalInverse_deriv hβ P).differentiableAt.hasDerivAt
  have iN := (saddleLocalInverse_deriv hβ N).differentiableAt.hasDerivAt
  have H₁ : HasDerivAt (saddleLocalRayPoint W β true)
      ((β:ℂ)*(deriv (saddleLocalInverse β) (p t)*(k*((1/(2*Real.sqrt t):ℝ):ℂ)))) t :=
    ((iP.comp t dP).const_mul (β:ℂ)).const_add ((β:ℂ)*I)
  have H₂ : HasDerivAt (saddleLocalRayPoint W β false)
      ((β:ℂ)*(deriv (saddleLocalInverse β) (-p t)*(-(k*((1/(2*Real.sqrt t):ℝ):ℂ))))) t :=
    ((iN.comp t dP.neg).const_mul (β:ℂ)).const_add ((β:ℂ)*I)
  have E (right : Bool) : saddleLocalRayPoint W β right =ᶠ[𝓝 t] saddleRayPoint hW hβ right := by
    filter_upwards [eventually_gt_nhds ht,(dP.continuousAt.norm.eventually_lt continuousAt_const P)]
      with u hu pu using (saddleLocalRayPoint_eq hW hβ right hu pu.le).symm
  rw [(H₁.congr_of_eventuallyEq (E true).symm).deriv,(H₂.congr_of_eventuallyEq (E false).symm).deriv]
  push_cast
  change _ = C*(Real.sqrt t:ℂ)⁻¹*((deriv (saddleLocalInverse β) (p t)+deriv (saddleLocalInverse β) (-p t))/2)
  unfold C
  ring

theorem saddleRayJacobian_local_error {W β m t : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t) (hT : t ≤ saddleLambda W m β/(4*m)) :
    let p := saddleRayLocalCoord W β t
    ‖(deriv (saddleLocalInverse β) p+deriv (saddleLocalInverse β) (-p))/2-1‖ ≤
      (8*m/saddleLambda W m β)*t := by
  let p := saddleRayLocalCoord W β t
  let C := saddleValue W β
  let b := β^2*Real.sin β
  have cp := saddleValue_norm_pos W hβ
  have bp : 0 < b := mul_pos (pow_pos hβ.1 2) (saddleSine_pos hβ)
  have a : saddleLambda W m β = m*b/‖C‖ := by unfold saddleLambda b; ring
  have z : ‖p‖^2 = (‖C‖/b)*t := saddleRayLocalCoord_norm_sq hβ ht.le
  have k : t ≤ b/(4*‖C‖) := by rw [a] at hT; convert hT using 1 <;>
    field_simp [hm.ne',cp.ne'] <;> ring
  have p₀ : ‖p‖ ≤ 1/2 := by
    apply (sq_le_sq₀ (norm_nonneg p) (by norm_num)).mp
    rw [z]
    refine (mul_le_mul_of_nonneg_left k (by positivity)).trans_eq ?_
    have cp₀ : ‖C‖ ≠ 0 := cp.ne'
    field_simp [cp₀,bp.ne'] <;> ring
  apply (saddleInverse_pair_error hβ p₀).trans_eq
  rw [z,a]
  field_simp [hm.ne',cp.ne',bp.ne'] <;> ring

theorem saddleRayPoint_continuousAt_zero {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) :
    ContinuousAt (saddleRayPoint hW hβ right) 0 := by
  have Z : saddleLocalInverse β 0 = 0 := by
    have e := saddleLocalInverse_relative_error hβ (p := 0) (by norm_num)
    simp only [sub_zero,norm_zero,mul_zero,norm_le_zero_iff] at e
    exact e
  let p (t : ℝ) := if right then saddleRayLocalCoord W β t else -saddleRayLocalCoord W β t
  have cP₀ : Continuous (saddleRayLocalCoord W β) := continuous_const.mul
    (Complex.continuous_ofReal.comp Real.continuous_sqrt)
  have cP : Continuous p := by
    cases right
    · simpa [p] using cP₀.neg
    · simpa [p] using cP₀
  have p₀ : p 0 = 0 := by cases right <;> simp [p,saddleRayLocalCoord]
  have A : ContinuousAt (saddleLocalInverse β) (p 0) := by
    rw [p₀]
    exact (saddleLocalInverse_deriv hβ (p := 0) (by norm_num)).continuousAt
  have c : ContinuousAt (saddleLocalRayPoint W β right) 0 := by
    exact continuousAt_const.add ((A.comp cP.continuousAt).const_mul _)
  have B : ‖saddleRayLocalCoord W β 0‖ < 19/25 := by norm_num [saddleRayLocalCoord]
  have eq : saddleLocalRayPoint W β right =ᶠ[𝓝 (0:ℝ)] saddleRayPoint hW hβ right := by
    filter_upwards [cP₀.continuousAt.norm.eventually_lt continuousAt_const B] with t ht
    rcases le_or_gt t 0 with h | h
    · simp only [saddleRayPoint,saddleRayReal_of_nonpos hW hβ right h,saddleGraphPoint,
        saddleGraphAngle,ite_true,saddleLocalRayPoint,saddleRayLocalCoord,Real.sqrt_eq_zero_of_nonpos h,
        ofReal_zero,mul_zero,neg_zero,ite_self,Z,zero_add,add_zero]
    · exact (saddleLocalRayPoint_eq hW hβ right h ht.le).symm
  exact c.congr eq

end GLZ.PositivePhase
