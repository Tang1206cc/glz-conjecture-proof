module

public import GLZ.SaddleGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-! Each half of the graph has radial range `(0, ∞)`. The lower
endpoint follows from the real saddle maximum, and the upper endpoint
follows from an elementary lower bound on the hyperbolic sine. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Metric Filter
open scoped Topology

theorem saddleGraphAngle_mem {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleGraphAngle W β v ∈ Ioo (0:ℝ) Real.pi := by
  by_cases h : v = 0
  · unfold saddleGraphAngle
    rw [if_pos h]
    exact ⟨hβ.1,by linarith only [hβ.2,Real.pi_pos]⟩
  obtain ⟨s,p,_⟩ := saddleSeam_spec hβ h
  have d := (saddleGraphAngle_spec hW hβ h).1
  rcases lt_or_gt_of_ne h with l | l
  · rw [if_pos l] at d
    exact ⟨d.1,by linarith only [p,d.2,Real.pi_pos]⟩
  · rw [if_neg (not_lt_of_ge l.le)] at d
    exact ⟨hβ.1.trans (s.trans d.1),d.2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem realAtZero_le_saddle {β δ : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    (hδ : δ ∈ Icc (0:ℝ) Real.pi) : 2*(Real.sin δ-Real.cos β*δ) ≤ realPart β := by
  let f (x : ℝ) := 2*(Real.sin x-Real.cos β*x)
  have βπ : β ≤ Real.pi := by linarith only [hβ.2,Real.pi_pos]
  have eq : f β = realPart β := by unfold f realPart; ring
  have D (x : ℝ) : HasDerivAt f (2*(Real.cos x-Real.cos β)) x := by
    have d := ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).const_mul (Real.cos β))).const_mul 2
    change HasDerivAt f _ x at d
    simpa only [mul_one] using d
  rcases le_total δ β with h | h
  · have M : MonotoneOn f (Icc 0 β) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 β)
        (fun x _ => (D x).continuousAt.continuousWithinAt)
        (fun x _ => (D x).differentiableAt.differentiableWithinAt)
      intro x hx
      have h := (show x ∈ Icc 0 β from interior_subset hx)
      rw [(D x).deriv]
      exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_cos_of_nonneg_of_le_pi h.1 βπ h.2))
    exact (M ⟨hδ.1,h⟩ ⟨hβ.1.le,le_rfl⟩ h).trans_eq eq
  · have M : AntitoneOn f (Icc β Real.pi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc β Real.pi)
        (fun x _ => (D x).continuousAt.continuousWithinAt)
        (fun x _ => (D x).differentiableAt.differentiableWithinAt)
      intro x hx
      have h := (show x ∈ Icc β Real.pi from interior_subset hx)
      rw [(D x).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (sub_nonpos.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hβ.1.le h.2 h.1))
    exact (M ⟨le_rfl,βπ⟩ ⟨h,hδ.2⟩ h).trans_eq eq

private theorem saddleGraphTime_zero {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleGraphTime W β 0 = 0 := by
  have e : saddleGraphAngle W β 0 = β := by simp [saddleGraphAngle]
  unfold saddleGraphTime saddleGraphPoint
  rw [e,ofReal_zero,zero_add,saddleParameter_at_saddle,saddleValue_re,
    div_self (realPart_pos hβ).ne',sub_self]

theorem saddleGraphTime_tendsto_zero {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) : Tendsto (saddleGraphTime W β) (𝓝 0) (𝓝 0) := by
  let f (v : ℝ) := 2*(Real.cosh v-1)/realPart β
  have f₀ : f 0 = 0 := by simp [f]
  have cf : Continuous f := by unfold f; fun_prop
  have P (v : ℝ) : 0 ≤ saddleGraphTime W β v := by
    by_cases h : v = 0
    · rw [h,saddleGraphTime_zero hβ]
    · exact (saddleGraphTime_pos hW hβ h).le
  have Q (v : ℝ) : saddleGraphTime W β v ≤ f v := by
    let δ := saddleGraphAngle W β v
    have hδ := saddleGraphAngle_mem (v := v) hW hβ
    have e := realAtZero_le_saddle hβ (Ioo_subset_Icc_self hδ)
    have b := (mul_le_of_le_one_right (sub_nonneg.mpr (Real.one_le_cosh v)) (Real.sin_le_one δ))
    have rp := realPart_pos hβ
    unfold saddleGraphTime f
    rw [sub_le_iff_le_add,div_add_one rp.ne',div_le_div_iff_of_pos_right rp,saddleGraphPoint,
      (saddleParameter_parts W (Real.cos β) v δ).1]
    nlinarith only [e,b]
  have G : Tendsto f (𝓝 0) (𝓝 0) := by
    have E : Tendsto f (𝓝 (0:ℝ)) (𝓝 (f 0)) := cf.continuousAt.tendsto
    simpa only [f₀] using E
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds G P Q

private theorem abs_sinh_le_complex (v δ : ℝ) :
    |Real.sinh v| ≤ ‖Complex.sinh ((v:ℂ)+(δ:ℂ)*I)‖ := by
  have Z : ‖Complex.sinh ((v:ℂ)+(δ:ℂ)*I)‖^2 =
      (Real.sinh v)^2+(Real.sin δ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,
      ← ofReal_sinh,← ofReal_cosh,← ofReal_sin,← ofReal_cos]
    simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      zero_add,add_zero,sub_zero,mul_one]
    have a := Real.cosh_sq_sub_sinh_sq v
    have b := Real.sin_sq_add_cos_sq δ
    linear_combination (Real.sin δ)^2*a+(Real.sinh v)^2*b
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,Z]
  linarith only [sq_nonneg (Real.sin δ)]

theorem saddleGraph_growth {W β v : ℝ} (hW : 0 < W) (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    (hv : v ≠ 0) :
    |v|^2/2-|v|-W-2*Real.pi ≤ (1+saddleGraphTime W β v)*‖saddleValue W β‖ := by
  let z := saddleGraphPoint W β v
  let δ := saddleGraphAngle W β v
  let C := saddleParameter W (Real.cos β) z
  have d := saddleGraphAngle_mem (v := v) hW hβ
  have n : ‖z‖ ≤ |v|+Real.pi := by
    unfold z saddleGraphPoint
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_eq_abs,Real.norm_of_nonneg d.1.le]
    linarith only [d.2]
  have sn : 2*|Real.sinh v| ≥ |v|+|v|^2/2 := by
    have p := Real.quadratic_le_exp_of_nonneg (abs_nonneg v)
    have n := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg v))
    have e : |Real.sinh v| = Real.sinh |v| := by
      rcases le_total 0 v with h | h
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_nonpos h,Real.sinh_neg,abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
    rw [e,Real.sinh_eq]
    linarith only [p,n]
  have e : 2*Complex.sinh z = (W:ℂ)+2*(Real.cos β:ℂ)*z+I*C := by
    unfold C saddleParameter schlafliAction
    ring_nf
    rw [I_sq]
    ring
  have B := norm_add_le ((W:ℂ)+2*(Real.cos β:ℂ)*z) (I*C)
  rw [← e,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,norm_mul,norm_I,one_mul] at B
  have U := norm_add_le (W:ℂ) (2*(Real.cos β:ℂ)*z)
  have βp : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos,hβ.1],hβ.2⟩
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg hW.le,Real.norm_of_nonneg βp.le,
    show ‖(2:ℂ)‖ = 2 by norm_num] at U
  have v' := mul_le_of_le_one_left (norm_nonneg z) (Real.cos_le_one β)
  have L := mul_le_mul_of_nonneg_left (abs_sinh_le_complex v δ) (show (0:ℝ) ≤ 2 by norm_num)
  change 2*|Real.sinh v| ≤ 2*‖Complex.sinh z‖ at L
  have X : |v|^2/2-|v|-W-2*Real.pi ≤ ‖C‖ := by linarith only [B,U,v',n,sn,L]
  have ray := saddleGraphPoint_ray hW hβ hv
  change C = _ at ray
  rw [ray,norm_mul,norm_real,Real.norm_of_nonneg
    (by linarith only [saddleGraphTime_pos hW hβ hv] : 0 ≤ 1+saddleGraphTime W β v),
    mul_comm] at X
  simpa only [mul_comm Real.pi (2:ℝ),mul_comm ‖saddleValue W β‖] using X

theorem saddleGraphTime_inverse {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t) :
    (∃! v : ℝ, v < 0 ∧ saddleGraphTime W β v = t) ∧
    (∃! v : ℝ, 0 < v ∧ saddleGraphTime W β v = t) := by
  let f := saddleGraphTime W β
  let L := ‖saddleValue W β‖
  have lp : 0 < L := saddleValue_norm_pos W hβ
  have H : ∀ᶠ v in 𝓝 (0:ℝ), f v < t :=
    (saddleGraphTime_tendsto_zero hW hβ).eventually (eventually_lt_nhds ht)
  have H' : {v : ℝ | f v < t} ∈ 𝓝 0 := H
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp H'
  let r₀ := r/2
  have p : 0 < r₀ := half_pos rp
  have near : f (-r₀) < t ∧ f r₀ < t := by
    have b : r₀ < r := half_lt_self rp
    exact ⟨sub (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_pos p] using b),
      sub (by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos p] using b)⟩
  let R := 5+r₀+(1+t)*L+W+2*Real.pi
  have Rp : 0 < R := by unfold R; positivity
  have rR : r₀ < R := by
    unfold R
    linarith only [Real.pi_pos,hW,mul_pos (by positivity : 0 < 1+t) lp]
  have far (v : ℝ) (hv : |v| = R) : t < f v := by
    have vn : v ≠ 0 := by intro e; rw [e,abs_zero] at hv; exact Rp.ne' hv.symm
    have h := saddleGraph_growth hW hβ vn
    rw [hv] at h
    have q : (1+t)*L < R^2/2-R-W-2*Real.pi := by
      have R₀ : 4 < R := by unfold R; linarith only [p,hW,Real.pi_pos,mul_pos (by positivity : 0 < 1+t) lp]
      have E : R ≤ R^2/2-R := by nlinarith only [mul_pos Rp (sub_pos.mpr R₀)]
      have d : (1+t)*L < R-W-2*Real.pi := by unfold R; linarith only [p]
      exact d.trans_le (by linarith only [E])
    have e := lt_of_mul_lt_mul_right (q.trans_le h) lp.le
    linarith only [e]
  have c (v : ℝ) (hv : v ≠ 0) : ContinuousAt f v :=
    (saddleGraphTime_deriv hW hβ hv).continuousAt
  have c₀ : ContinuousOn f (Icc (-R) (-r₀)) := fun v hv =>
    (c v (lt_of_le_of_lt hv.2 (neg_neg_of_pos p)).ne).continuousWithinAt
  have c₁ : ContinuousOn f (Icc r₀ R) := fun v hv => (c v (p.trans_le hv.1).ne').continuousWithinAt
  obtain ⟨x,xm,ex⟩ := intermediate_value_Ioo' (neg_le_neg rR.le) c₀
    (show t ∈ Ioo (f (-r₀)) (f (-R)) from ⟨near.1,far _ (by rw [abs_neg,abs_of_pos Rp])⟩)
  obtain ⟨y,ym,ey⟩ := intermediate_value_Ioo rR.le c₁
    (show t ∈ Ioo (f r₀) (f R) from ⟨near.2,far _ (abs_of_pos Rp)⟩)
  obtain ⟨anti,mono⟩ := saddleGraphTime_strictMono hW hβ
  have xn : x < 0 := xm.2.trans (neg_neg_of_pos p)
  have yp : 0 < y := p.trans ym.1
  exact ⟨⟨x,⟨xn,ex⟩,fun u hu => anti.injOn hu.1 xn (hu.2.trans ex.symm)⟩,
    ⟨y,⟨yp,ey⟩,fun u hu => mono.injOn hu.1 yp (hu.2.trans ey.symm)⟩⟩

end GLZ.PositivePhase
