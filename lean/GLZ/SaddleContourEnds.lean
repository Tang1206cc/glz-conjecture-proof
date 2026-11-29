module

public import GLZ.SaddleRayBranches
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! At the ends of the contour, vertical joins from the original broken
contour to the exact saddle ray have vanishing integrals. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def saddleContourExponential (W β q : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I*(q:ℂ)*saddleParameter W (Real.cos β) z)

theorem norm_saddleContourExponential (W β q : ℝ) (z : ℂ) :
    ‖saddleContourExponential W β q z‖ = Real.exp (-q*(saddleParameter W (Real.cos β) z).im) := by
  simp only [saddleContourExponential,norm_exp,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
    zero_mul,mul_zero,one_mul,sub_zero,zero_add,zero_sub,neg_mul]

theorem saddle_original_left_im {W β v : ℝ} (hv : v ≤ 0) :
    W+2*(1-Real.cos β)*|v| ≤ (saddleParameter W (Real.cos β) (v:ℂ)).im := by
  have e := (saddleParameter_parts W (Real.cos β) v 0).2
  simp only [ofReal_zero,zero_mul,add_zero,Real.cos_zero,mul_one] at e
  rw [e,abs_of_nonpos hv]
  linarith only [Real.sinh_le_self_iff.mpr hv]

theorem saddle_original_right_im (W β v : ℝ) :
    (saddleParameter W (Real.cos β) ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)).im = W+2*Real.cos β*v := by
  rw [(saddleParameter_parts W (Real.cos β) v (Real.pi/2)).2,Real.cos_pi_div_two,mul_zero,sub_zero]
  ring

private theorem saddle_vertical_im_ge_min {W β v a b y : ℝ}
    (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) (hy : y ∈ uIcc a b) :
    let C (δ : ℝ) := (saddleParameter W (Real.cos β) ((v:ℂ)+(δ:ℂ)*I)).im
    min (C a) (C b) ≤ C y := by
  let C (δ : ℝ) := (saddleParameter W (Real.cos β) ((v:ℂ)+(δ:ℂ)*I)).im
  have ym := uIcc_subset_Icc ha hb hy
  have im (u : ℝ) : C u = W+2*(Real.cos β*v-Real.sinh v*Real.cos u) :=
    (saddleParameter_parts W (Real.cos β) v u).2
  have mono {x z : ℝ} (hx : x ∈ Icc 0 Real.pi) (hz : z ∈ Icc 0 Real.pi) (e : x ≤ z)
      (p : 0 ≤ Real.sinh v) : C x ≤ C z := by
    rw [im,im]
    linarith only [mul_le_mul_of_nonneg_left (Real.strictAntiOn_cos.antitoneOn hx hz e) p]
  have anti {x z : ℝ} (hx : x ∈ Icc 0 Real.pi) (hz : z ∈ Icc 0 Real.pi) (e : x ≤ z)
      (p : Real.sinh v ≤ 0) : C z ≤ C x := by
    rw [im,im]
    linarith only [mul_le_mul_of_nonpos_left (Real.strictAntiOn_cos.antitoneOn hx hz e) p]
  rcases le_total a b with e | e
  · rw [uIcc_of_le e] at hy
    rcases le_total 0 (Real.sinh v) with p | p
    · exact (min_le_left _ _).trans (mono ha ym hy.1 p)
    · exact (min_le_right _ _).trans (anti ym hb hy.2 p)
  · rw [uIcc_of_ge e] at hy
    rcases le_total 0 (Real.sinh v) with p | p
    · exact (min_le_right _ _).trans (mono hb ym hy.1 p)
    · exact (min_le_left _ _).trans (anti ym ha hy.2 p)

noncomputable def saddleEndAngle (right : Bool) : ℝ := if right then Real.pi/2 else 0

noncomputable def saddleVerticalConnector {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (q t : ℝ) : ℂ :=
  let v := saddleRayReal hW hβ right t
  (∫ δ in saddleEndAngle right..saddleGraphAngle W β v,
    saddleContourExponential W β q ((v:ℂ)+(δ:ℂ)*I))*I

theorem saddleVerticalConnector_primitive {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (q t : ℝ) {P : ℂ → ℂ}
    (d : ∀ z, HasDerivAt P (saddleContourExponential W β q z) z) :
    let v := saddleRayReal hW hβ right t
    saddleVerticalConnector hW hβ right q t =
      P (saddleRayPoint hW hβ right t)-P ((v:ℂ)+(saddleEndAngle right:ℂ)*I) := by
  let v := saddleRayReal hW hβ right t
  let z (δ : ℝ) := (v:ℂ)+(δ:ℂ)*I
  have dp (δ : ℝ) : HasDerivAt z I δ := by
    have d₀ : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 δ := Complex.ofRealCLM.hasDerivAt
    simpa only [z,one_mul] using (d₀.mul_const I).const_add (v:ℂ)
  have F : Continuous (fun δ => saddleContourExponential W β q (z δ)*I) := by
    unfold saddleContourExponential saddleParameter schlafliAction z
    fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun δ (_ : δ ∈ uIcc (saddleEndAngle right) (saddleGraphAngle W β v)) => (d (z δ)).comp δ (dp δ))
    (F.intervalIntegrable (saddleEndAngle right) (saddleGraphAngle W β v))
  rw [intervalIntegral.integral_mul_const] at e
  exact e

theorem saddleVerticalConnector_tendsto {W β q : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q) (right : Bool) :
    Tendsto (saddleVerticalConnector hW hβ right q) atTop (𝓝 0) := by
  let v := saddleRayReal hW hβ right
  let a := saddleEndAngle right
  let δ (t : ℝ) := saddleGraphAngle W β (v t)
  let ν := Real.cos β
  let b := 2*min ν (1-ν)
  let M (t : ℝ) := min (W+b*|v t|) (W*(1+t))
  have vp : 0 < ν := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1,Real.pi_pos],hβ.2⟩
  have vl : ν < 1 := by
    have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show β ∈ Icc 0 Real.pi from ⟨hβ.1.le,by linarith only [hβ.2,Real.pi_pos]⟩) hβ.1
    simpa only [Real.cos_zero] using h
  have bp : 0 < b := mul_pos (by norm_num) (lt_min vp (sub_pos.mpr vl))
  have av : Tendsto (fun t => |v t|) atTop atTop := by
    cases right
    · exact tendsto_abs_atBot_atTop.comp (saddleRayReal_tendsto_left hW hβ)
    · exact tendsto_abs_atTop_atTop.comp (saddleRayReal_tendsto_right hW hβ)
  have L : Tendsto (fun t => W+b*|v t|) atTop atTop :=
    tendsto_atTop_add_const_left _ W (av.const_mul_atTop bp)
  have R : Tendsto (fun t : ℝ => W*(1+t)) atTop atTop :=
    (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id).const_mul_atTop hW
  have p : Tendsto M atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [tendsto_atTop.1 L y,tendsto_atTop.1 R y] with t h₁ h₂
    exact le_min h₁ h₂
  have lim : Tendsto (fun t => Real.pi*Real.exp (-q*M t)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (p.const_mul_atTop_of_neg (neg_lt_zero.mpr hq))).const_mul Real.pi
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have aa : a ∈ Icc 0 Real.pi := by
    cases right
    · exact ⟨le_rfl,Real.pi_pos.le⟩
    · exact ⟨Real.pi_div_two_pos.le,half_le_self Real.pi_pos.le⟩
  have da : δ t ∈ Icc 0 Real.pi := Ioo_subset_Icc_self (saddleGraphAngle_mem (v := v t) hW hβ)
  have Z := (saddleRayReal_spec hW hβ right ht).1
  have old : W+b*|v t| ≤ (saddleParameter W (Real.cos β) ((v t:ℂ)+(a:ℂ)*I)).im := by
    cases right
    · change v t < 0 at Z
      have o := saddle_original_left_im (W := W) (β := β) Z.le
      have e := mul_le_mul_of_nonneg_right (min_le_right ν (1-ν)) (abs_nonneg (v t))
      unfold a b saddleEndAngle
      simp only [Bool.false_eq_true,if_false,ofReal_zero,zero_mul,add_zero]
      linarith only [o,e]
    · change 0 < v t at Z
      unfold a b saddleEndAngle
      simp only [if_true,saddle_original_right_im,abs_of_pos Z]
      have e := mul_le_mul_of_nonneg_right (min_le_left ν (1-ν)) Z.le
      linarith only [e]
  have new : (saddleParameter W (Real.cos β) ((v t:ℂ)+(δ t:ℂ)*I)).im = W*(1+t) := by
    have E := congrArg Complex.im (saddleRayPoint_exact hW hβ right ht)
    simpa only [saddleRayPoint,saddleGraphPoint,mul_im,saddleValue_im,ofReal_re,ofReal_im,
      mul_zero,zero_add] using E
  have norm_bound (x : ℝ) (hx : x ∈ uIoc a (δ t)) :
      ‖saddleContourExponential W β q ((v t:ℂ)+(x:ℂ)*I)‖ ≤ Real.exp (-q*M t) := by
    have o := saddle_vertical_im_ge_min (W := W) (β := β) (v := v t) aa da (uIoc_subset_uIcc hx)
    change min _ ((saddleParameter W (Real.cos β) ((v t:ℂ)+(δ t:ℂ)*I)).im) ≤ _ at o
    rw [new] at o
    have B := (min_le_min old (le_refl (W*(1+t)))).trans o
    rw [norm_saddleContourExponential,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left B (neg_nonpos.mpr hq.le)
  have L : |δ t-a| ≤ Real.pi := abs_le.mpr ⟨by linarith only [aa.2,da.1],by linarith only [aa.1,da.2]⟩
  unfold saddleVerticalConnector
  rw [norm_mul,norm_I,mul_one,mul_comm Real.pi]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const norm_bound).trans
    (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le)

end GLZ.PositivePhase
