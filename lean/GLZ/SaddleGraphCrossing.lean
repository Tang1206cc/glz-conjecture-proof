module

public import GLZ.SaddleGraphGeometry
import Mathlib.Topology.Order.IntermediateValue

/-! The two halves of the saddle contour cross the desired parameter ray
once at each signed real coordinate. The angular crossings are transverse. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def saddleGraphGap (W β v δ : ℝ) : ℝ :=
  realPart β*(W+2*(Real.cos β*v-Real.sinh v*Real.cos δ))-
    W*(2*(Real.cosh v*Real.sin δ-Real.cos β*δ))

noncomputable def saddleGraphAngular (W β v δ : ℝ) : ℝ :=
  2*realPart β*Real.sinh v*Real.sin δ-2*W*(Real.cosh v*Real.cos δ-Real.cos β)

theorem saddleGraphGap_eq (W β v δ : ℝ) :
    let C := saddleParameter W (Real.cos β) ((v:ℂ)+(δ:ℂ)*I)
    saddleGraphGap W β v δ = realPart β*C.im-W*C.re := by
  dsimp only
  rw [(saddleParameter_parts W (Real.cos β) v δ).1,
    (saddleParameter_parts W (Real.cos β) v δ).2]
  rfl

theorem saddleGraphGap_deriv (W β v δ : ℝ) :
    HasDerivAt (saddleGraphGap W β v) (saddleGraphAngular W β v δ) δ := by
  have a := (((Real.hasDerivAt_cos δ).const_mul (Real.sinh v)).const_sub
    (Real.cos β*v)).const_mul 2
  have b := (((Real.hasDerivAt_sin δ).const_mul (Real.cosh v)).sub
    ((hasDerivAt_id δ).const_mul (Real.cos β))).const_mul 2
  have D := ((a.const_add W).const_mul (realPart β)).sub (b.const_mul W)
  convert D using 1
  · rfl
  · unfold saddleGraphAngular
    ring

theorem saddleGraphAngular_deriv (W β v δ : ℝ) :
    HasDerivAt (saddleGraphAngular W β v)
      (2*realPart β*Real.sinh v*Real.cos δ+2*W*Real.cosh v*Real.sin δ) δ := by
  have a := (Real.hasDerivAt_sin δ).const_mul (2*realPart β*Real.sinh v)
  have b := (((Real.hasDerivAt_cos δ).const_mul (Real.cosh v)).sub_const
    (Real.cos β)).const_mul (2*W)
  convert a.sub b using 1
  · rfl
  · ring

theorem saddleGraphGap_seam_neg {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    saddleGraphGap W β v (saddleSeam β v) < 0 := by
  rw [saddleGraphGap_eq,saddleSeam_clock hβ hv]
  have q := mul_lt_mul_of_pos_left (saddleSeam_real_gt (W := W) hβ hv) hW
  linarith only [q]

theorem saddleGraph_left_crossing {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v < 0) :
    ∃ δ : ℝ, δ ∈ Ioo 0 (saddleSeam β v) ∧ saddleGraphGap W β v δ = 0 ∧
      saddleGraphAngular W β v δ < 0 ∧
      ∀ x ∈ Ioo 0 (saddleSeam β v), saddleGraphGap W β v x = 0 → x = δ := by
  let c := saddleSeam β v
  let f := saddleGraphGap W β v
  let d := saddleGraphAngular W β v
  obtain ⟨bc,cp,_⟩ := saddleSeam_spec hβ hv.ne
  have c₀ : 0 < c := hβ.1.trans bc
  have r := realPart_pos hβ
  have s : Real.sinh v < 0 := Real.sinh_neg_iff.mpr hv
  have vp : Real.sinh v < v := Real.sinh_lt_self_iff.mpr hv
  have sn : 0 < Real.cos β*v-Real.sinh v := by
    have h := mul_le_mul_of_nonpos_right (Real.cos_le_one β) hv.le
    linarith only [vp,h]
  have a : 0 < f 0 := by
    unfold f saddleGraphGap
    simp only [Real.sin_zero,Real.cos_zero,mul_zero,mul_one,sub_self,sub_zero]
    exact mul_pos r (add_pos hW (mul_pos (by norm_num) sn))
  have b : f c < 0 := saddleGraphGap_seam_neg hW hβ hv.ne
  have D (u : ℝ) : HasDerivAt f (d u) u := saddleGraphGap_deriv W β v u
  have C : Continuous f := (show Differentiable ℝ f from fun u => (D u).differentiableAt).continuous
  have dn (u : ℝ) (hu : u ∈ Icc 0 c) : d u < 0 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi hu.1
      (by linarith only [cp,Real.pi_pos] : c ≤ Real.pi) hu.2
    have nc := (saddleSeam_cos_bound hβ hv.ne).trans_le
      (mul_le_mul_of_nonneg_left h (Real.cosh_pos v).le)
    have ns := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans (by linarith only [cp,Real.pi_pos]))
    unfold d saddleGraphAngular
    apply sub_neg_of_lt
    have h₁ : 2*realPart β*Real.sinh v*Real.sin u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) s.le) ns
    exact h₁.trans_lt (mul_pos (by positivity) (sub_pos.mpr nc))
  have anti : StrictAntiOn f (Icc 0 c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 c) C.continuousOn
    intro u hu
    rw [(D u).deriv]
    exact dn u (interior_subset hu)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo' c₀.le C.continuousOn
    (show (0:ℝ) ∈ Ioo (f c) (f 0) from ⟨b,a⟩)
  refine ⟨u,hu,eu,dn u (Ioo_subset_Icc_self hu),?_⟩
  intro x hx ex
  exact anti.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hu) (ex.trans eu.symm)

theorem saddleGraph_right_crossing {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : 0 < v) :
    ∃ δ : ℝ, δ ∈ Ioo (saddleSeam β v) Real.pi ∧ saddleGraphGap W β v δ = 0 ∧
      0 < saddleGraphAngular W β v δ ∧
      ∀ x ∈ Ioo (saddleSeam β v) Real.pi, saddleGraphGap W β v x = 0 → x = δ := by
  let c := saddleSeam β v
  let f := saddleGraphGap W β v
  let d := saddleGraphAngular W β v
  obtain ⟨bc,cp,_⟩ := saddleSeam_spec hβ hv.ne'
  have c₀ : 0 < c := hβ.1.trans bc
  have cπ : c ≤ Real.pi := by linarith only [cp,Real.pi_pos]
  have r := realPart_pos hβ
  have n : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos,hβ.1],hβ.2⟩
  have s : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have a : f c < 0 := saddleGraphGap_seam_neg hW hβ hv.ne'
  have b : 0 < f Real.pi := by
    unfold f saddleGraphGap
    rw [Real.sin_pi,Real.cos_pi]
    have p : 0 < W+2*(Real.cos β*v+Real.sinh v) := by linarith only [hW,mul_pos n hv,s]
    have q : 0 < W*(2*(Real.cos β*Real.pi)) := by positivity
    simp only [mul_zero,zero_sub,mul_neg,sub_neg_eq_add,mul_one]
    exact add_pos (mul_pos r p) q
  have D (u : ℝ) : HasDerivAt f (d u) u := saddleGraphGap_deriv W β v u
  have C : Continuous f := (show Differentiable ℝ f from fun u => (D u).differentiableAt).continuous
  have da (u : ℝ) (hu : u ∈ Icc (Real.pi/2) Real.pi) : 0 < d u := by
    have co : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
      hu.1 (by linarith only [hu.2,Real.pi_pos])
    have si := Real.sin_nonneg_of_nonneg_of_le_pi (Real.pi_div_two_pos.le.trans hu.1) hu.2
    have h : Real.cosh v*Real.cos u-Real.cos β < 0 :=
      sub_neg_of_lt ((mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos v).le co).trans_lt n)
    unfold d saddleGraphAngular
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) h).trans_le (by positivity))
  have dm : MonotoneOn d (Icc c (Real.pi/2)) := by
    have E (u : ℝ) := saddleGraphAngular_deriv W β v u
    apply monotoneOn_of_deriv_nonneg (convex_Icc c _) (fun u _ => (E u).continuousAt.continuousWithinAt)
      (fun u _ => (E u).differentiableAt.differentiableWithinAt)
    intro u hu
    have he := interior_subset hu
    have p : 0 ≤ u := c₀.le.trans he.1
    have co := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [p,Real.pi_pos],he.2⟩
    have si := Real.sin_nonneg_of_nonneg_of_le_pi p (he.2.trans (half_le_self Real.pi_pos.le))
    exact (E u).deriv.symm ▸ (by positivity)
  have crossing (u : ℝ) (hu : u ∈ Ioo c Real.pi) (eu : f u = 0) :
      ∀ x ∈ Icc u Real.pi, 0 < d x := by
    intro x hx
    rcases le_total (Real.pi/2) x with hp | hp
    · exact da x ⟨hp,hx.2⟩
    · obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope f d hu.1 C.continuousOn (fun z _ => D z)
      rw [eu,zero_sub] at ey
      have p : 0 < d y := ey.symm ▸ div_pos (neg_pos.mpr a) (sub_pos.mpr hu.1)
      exact p.trans_le (dm ⟨hy.1.le,hy.2.le.trans (hx.1.trans hp)⟩
        ⟨hu.1.le.trans hx.1,hp⟩ (hy.2.le.trans hx.1))
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo cπ C.continuousOn
    (show (0:ℝ) ∈ Ioo (f c) (f Real.pi) from ⟨a,b⟩)
  have du := crossing u hu eu u ⟨le_rfl,hu.2.le⟩
  refine ⟨u,hu,eu,du,?_⟩
  intro x hx ex
  rcases le_total x u with h | h
  · have mono : StrictMonoOn f (Icc x Real.pi) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x _) C.continuousOn
      intro z hz
      rw [(D z).deriv]
      exact crossing x hx ex z (interior_subset hz)
    exact mono.injOn ⟨le_rfl,hx.2.le⟩ ⟨h,hu.2.le⟩ (ex.trans eu.symm)
  · have mono : StrictMonoOn f (Icc u Real.pi) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc u _) C.continuousOn
      intro z hz
      rw [(D z).deriv]
      exact crossing u hu eu z (interior_subset hz)
    exact mono.injOn ⟨h,hx.2.le⟩ ⟨le_rfl,hu.2.le⟩ (ex.trans eu.symm)

end GLZ.PositivePhase
