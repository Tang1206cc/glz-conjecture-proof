module

public import GLZ.SaddleGraphCrossing
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Away from the saddle, the ray is a differentiable graph over its
signed real coordinate. The radial time is strictly monotone on each side. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter
open scoped Topology

private theorem mul_pos_iff_of_negative {x y : ℝ} (hx : x < 0) : 0 < x*y ↔ y < 0 := by
  simpa only [smul_eq_mul] using (smul_pos_iff_of_neg_left (b := y) hx)

noncomputable def saddleGraphAngle (W β v : ℝ) : ℝ :=
  if v = 0 then β else Classical.epsilon fun δ =>
    (if v < 0 then δ ∈ Ioo 0 (saddleSeam β v) else δ ∈ Ioo (saddleSeam β v) Real.pi) ∧
    saddleGraphGap W β v δ = 0 ∧ 0 < v*saddleGraphAngular W β v δ

private theorem saddleGraphAngle_unique {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    ∃! δ : ℝ,
      (if v < 0 then δ ∈ Ioo 0 (saddleSeam β v) else δ ∈ Ioo (saddleSeam β v) Real.pi) ∧
      saddleGraphGap W β v δ = 0 ∧ 0 < v*saddleGraphAngular W β v δ := by
  rcases lt_or_gt_of_ne hv with h | h
  · simp only [if_pos h,mul_pos_iff_of_negative h]
    obtain ⟨d,hd,eq,sgn,U⟩ := saddleGraph_left_crossing hW hβ h
    exact ⟨d,⟨hd,eq,sgn⟩,fun x hx => U x hx.1 hx.2.1⟩
  · simp only [if_neg (not_lt_of_ge h.le),mul_pos_iff_of_pos_left h]
    obtain ⟨d,hd,eq,sgn,U⟩ := saddleGraph_right_crossing hW hβ h
    exact ⟨d,⟨hd,eq,sgn⟩,fun x hx => U x hx.1 hx.2.1⟩

theorem saddleGraphAngle_spec {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    let δ := saddleGraphAngle W β v
    (if v < 0 then δ ∈ Ioo 0 (saddleSeam β v) else δ ∈ Ioo (saddleSeam β v) Real.pi) ∧
    saddleGraphGap W β v δ = 0 ∧ 0 < v*saddleGraphAngular W β v δ := by
  unfold saddleGraphAngle
  rw [if_neg hv]
  exact Classical.epsilon_spec (saddleGraphAngle_unique hW hβ hv).exists

theorem saddleGraphAngle_eq_of_conditions {W β v δ : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0)
    (hδ : if v < 0 then δ ∈ Ioo 0 (saddleSeam β v) else δ ∈ Ioo (saddleSeam β v) Real.pi)
    (h : saddleGraphGap W β v δ = 0) : saddleGraphAngle W β v = δ := by
  obtain ⟨hd,eq,_⟩ := saddleGraphAngle_spec hW hβ hv
  rcases lt_or_gt_of_ne hv with p | p
  · simp only [if_pos p] at hd hδ
    obtain ⟨x,_,_,_,U⟩ := saddleGraph_left_crossing hW hβ p
    exact (U _ hd eq).trans (U _ hδ h).symm
  · simp only [if_neg (not_lt_of_ge p.le)] at hd hδ
    obtain ⟨x,_,_,_,U⟩ := saddleGraph_right_crossing hW hβ p
    exact (U _ hd eq).trans (U _ hδ h).symm

noncomputable def saddleGraphHorizontal (W β v δ : ℝ) : ℝ :=
  2*realPart β*(Real.cos β-Real.cosh v*Real.cos δ)-2*W*Real.sinh v*Real.sin δ

private theorem saddleGraphGap_horizontal (W β v δ : ℝ) :
    HasDerivAt (fun x => saddleGraphGap W β x δ) (saddleGraphHorizontal W β v δ) v := by
  have a := (((hasDerivAt_id v).const_mul (Real.cos β)).sub
    ((Real.hasDerivAt_sinh v).mul_const (Real.cos δ))).const_mul 2
  have b := (((Real.hasDerivAt_cosh v).mul_const (Real.sin δ)).sub_const
    (Real.cos β*δ)).const_mul 2
  have d := ((a.const_add W).const_mul (realPart β)).sub (b.const_mul W)
  convert d using 1
  · rfl
  · unfold saddleGraphHorizontal
    simp only [mul_one]
    ring

theorem saddleGraphAngle_differentiableAt {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    DifferentiableAt ℝ (saddleGraphAngle W β) v := by
  let δ := saddleGraphAngle W β v
  let A := saddleGraphHorizontal W β
  let B := saddleGraphAngular W β
  let u : ℝ×ℝ := (v,δ)
  let a (x y : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (A x y)
  let b (x y : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (B x y)
  have da : ∀ᶠ p : ℝ×ℝ in 𝓝 u,
      HasFDerivAt (fun x => saddleGraphGap W β x p.2) (a p.1 p.2) p.1 :=
    Eventually.of_forall fun p => (saddleGraphGap_horizontal W β p.1 p.2).hasFDerivAt
  have db : ∀ᶠ p : ℝ×ℝ in 𝓝 u,
      HasFDerivAt (saddleGraphGap W β p.1) (b p.1 p.2) p.2 :=
    Eventually.of_forall fun p => (saddleGraphGap_deriv W β p.1 p.2).hasFDerivAt
  have ca : ContinuousAt (fun p : ℝ×ℝ => a p.1 p.2) u := by
    apply (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
    unfold A saddleGraphHorizontal
    fun_prop
  have cb : ContinuousAt (fun p : ℝ×ℝ => b p.1 p.2) u := by
    apply (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.continuousAt.comp
    unfold B saddleGraphAngular
    fun_prop
  obtain ⟨region,eq,sgn⟩ := saddleGraphAngle_spec hW hβ hv
  have bn : B v δ ≠ 0 := by
    intro e
    change 0 < v*B v δ at sgn
    rw [e,mul_zero] at sgn
    exact (lt_irrefl 0 sgn)
  have inv : (b v δ).IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := ContinuousLinearMap.toSpanSingleton ℝ (B v δ)⁻¹) <;>
      ext x <;> simp [b,mul_assoc,bn,mul_left_comm]
  let f := implicitFunctionOfBivariate da db ca cb inv
  have df : DifferentiableAt ℝ f v :=
    (hasStrictFDerivAt_implicitFunctionOfBivariate da db ca cb inv).hasFDerivAt.differentiableAt
  have ev : ∀ᶠ x in 𝓝 v, saddleGraphGap W β x (f x) = 0 := by
    have e := eventually_apply_implicitFunctionOfBivariate da db ca cb inv
    change ∀ᶠ x in 𝓝 v, saddleGraphGap W β x (f x) = saddleGraphGap W β v δ at e
    have z : saddleGraphGap W β v δ = 0 := eq
    rwa [z] at e
  have fv : f v = δ := eq_of_tendsto_nhds (tendsto_implicitFunctionOfBivariate da db ca cb inv)
  have c := df.continuousAt
  have seam : ContinuousAt (saddleSeam β) v := by
    have den := (Real.sinh_pos_iff.mpr (abs_pos.mpr hv)).ne'
    unfold saddleSeam
    exact Real.continuous_arccos.continuousAt.comp
      ((continuous_const.mul continuous_abs).continuousAt.div
        (Real.continuous_sinh.comp continuous_abs).continuousAt den)
  have E : ∀ᶠ x in 𝓝 v,
      (if x < 0 then f x ∈ Ioo 0 (saddleSeam β x) else f x ∈ Ioo (saddleSeam β x) Real.pi) ∧ x ≠ 0 := by
    rcases lt_or_gt_of_ne hv with h | h
    · simp only [if_pos h] at region
      filter_upwards [eventually_lt_nhds h,
        (continuousAt_const.eventually_lt c (by rw [fv]; exact region.1)),
        (c.eventually_lt seam (by rw [fv]; exact region.2))]
        with x hx h₀ h₁
      exact ⟨by simpa only [if_pos hx] using (show f x ∈ Ioo 0 (saddleSeam β x) from ⟨h₀,h₁⟩),
        hx.ne⟩
    · simp only [if_neg (not_lt_of_ge h.le)] at region
      filter_upwards [eventually_gt_nhds h,
        (seam.eventually_lt c (by rw [fv]; exact region.1)),
        (c.eventually_lt continuousAt_const (by rw [fv]; exact region.2))]
        with x hx h₀ h₁
      exact ⟨by simpa only [if_neg (not_lt_of_ge hx.le)] using
        (show f x ∈ Ioo (saddleSeam β x) Real.pi from ⟨h₀,h₁⟩),hx.ne'⟩
  apply df.congr_of_eventuallyEq
  filter_upwards [E,ev] with x hx ex
  exact saddleGraphAngle_eq_of_conditions hW hβ hx.2 hx.1 ex

noncomputable def saddleGraphPoint (W β v : ℝ) : ℂ :=
  (v:ℂ)+(saddleGraphAngle W β v:ℂ)*I

noncomputable def saddleGraphTime (W β v : ℝ) : ℝ :=
  (saddleParameter W (Real.cos β) (saddleGraphPoint W β v)).re/realPart β-1

theorem saddleGraphPoint_ray {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    saddleParameter W (Real.cos β) (saddleGraphPoint W β v) =
      saddleValue W β*((1+saddleGraphTime W β v:ℝ):ℂ) := by
  let C := saddleParameter W (Real.cos β) (saddleGraphPoint W β v)
  have h := (saddleGraphAngle_spec hW hβ hv).2.1
  rw [saddleGraphGap_eq] at h
  change realPart β*C.im-W*C.re = 0 at h
  have rp := realPart_pos hβ
  have E : 1+saddleGraphTime W β v = C.re/realPart β := by unfold saddleGraphTime C; ring
  change C = saddleValue W β*((1+saddleGraphTime W β v:ℝ):ℂ)
  rw [E]
  apply Complex.ext
  · simp only [mul_re,saddleValue_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    field_simp [rp.ne']
  · simp only [mul_im,saddleValue_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    rw [show W*(C.re/realPart β) = (W*C.re)/realPart β by ring]
    apply (eq_div_iff rp.ne').2
    linear_combination h

theorem saddleGraphTime_pos {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    0 < saddleGraphTime W β v := by
  let δ := saddleGraphAngle W β v
  let C := saddleParameter W (Real.cos β) (saddleGraphPoint W β v)
  obtain ⟨hδ,_,_⟩ := saddleGraphAngle_spec hW hβ hv
  obtain ⟨low,hi,eq⟩ := saddleSeam_spec hβ hv
  have cp : 0 < saddleSeam β v := hβ.1.trans low
  have cup : saddleSeam β v ≤ Real.pi := by linarith only [hi,Real.pi_pos]
  have L : W < C.im := by
    change W < (saddleParameter W (Real.cos β) ((v:ℂ)+(δ:ℂ)*I)).im
    rw [(saddleParameter_parts W (Real.cos β) v δ).2]
    have e : Real.sinh v*Real.cos (saddleSeam β v) = Real.cos β*v := by
      have h : Real.sinh v ≠ 0 := by
        intro e
        exact hv (Real.sinh_injective (e.trans Real.sinh_zero.symm))
      rw [eq]
      field_simp [h] <;> ring
    rw [← e,← mul_sub]
    rcases lt_or_gt_of_ne hv with h | h
    · simp only [if_pos h] at hδ
      have q := Real.strictAntiOn_cos ⟨hδ.1.le,hδ.2.le.trans cup⟩ ⟨cp.le,cup⟩ hδ.2
      linarith only [mul_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr h) (sub_neg.mpr q)]
    · simp only [if_neg (not_lt_of_ge h.le)] at hδ
      have q := Real.strictAntiOn_cos ⟨cp.le,cup⟩ ⟨cp.le.trans hδ.1.le,hδ.2.le⟩ hδ.1
      linarith only [mul_pos (Real.sinh_pos_iff.mpr h) (sub_pos.mpr q)]
  change W < (saddleParameter W (Real.cos β) (saddleGraphPoint W β v)).im at L
  rw [saddleGraphPoint_ray hW hβ hv,mul_im,saddleValue_im,ofReal_re,ofReal_im,mul_zero,zero_add] at L
  by_contra! h
  have q := mul_nonpos_of_nonneg_of_nonpos hW.le h
  nlinarith only [q,L]

theorem saddleParameterSlope_parts (β v δ : ℝ) :
    let D := 2*I*((Real.cos β:ℂ)-Complex.cosh ((v:ℂ)+(δ:ℂ)*I))
    D.re = 2*Real.sinh v*Real.sin δ ∧ D.im = 2*(Real.cos β-Real.cosh v*Real.cos δ) := by
  simp only [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,← ofReal_cos,← ofReal_sin,
    ← ofReal_cosh,← ofReal_sinh,add_re,add_im,mul_re,mul_im,sub_re,sub_im,ofReal_re,
    ofReal_im,I_re,I_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
  constructor <;> ring

theorem saddleGraphTime_deriv {W β v : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hv : v ≠ 0) :
    let z := saddleGraphPoint W β v
    let D := 2*I*((Real.cos β:ℂ)-Complex.cosh z)
    let d := saddleGraphAngular W β v (saddleGraphAngle W β v)
    HasDerivAt (saddleGraphTime W β) (Complex.normSq D/d) v := by
  let δ := saddleGraphAngle W β
  let a := deriv δ v
  let z := saddleGraphPoint W β
  let D := 2*I*((Real.cos β:ℂ)-Complex.cosh (z v))
  let d := saddleGraphAngular W β v (δ v)
  let T := saddleGraphTime W β
  let C (x : ℝ) := saddleParameter W (Real.cos β) (z x)
  have δd := (saddleGraphAngle_differentiableAt hW hβ hv).hasDerivAt.ofReal_comp
  have dz : HasDerivAt z (1+(a:ℂ)*I) v :=
    Complex.ofRealCLM.hasDerivAt.add (δd.mul_const I)
  have dc := (saddleParameter_deriv W (Real.cos β) (z v)).scomp v dz
  change HasDerivAt C ((1+(a:ℂ)*I)*D) v at dc
  rw [mul_comm (1+(a:ℂ)*I) D] at dc
  have re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v dc
  have im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt v dc
  simp only [Function.comp_def,reCLM_apply,imCLM_apply,mul_re,mul_im,add_re,add_im,
    one_re,one_im,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one]
    at re im
  have dT := (re.div_const (realPart β)).sub_const 1
  change HasDerivAt T ((D.re-D.im*a)/realPart β) v at dT
  have e : (fun x => realPart β*(C x).im-W*(C x).re) =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hv] with x hx
    have h := (saddleGraphAngle_spec hW hβ hx).2.1
    rw [saddleGraphGap_eq] at h
    exact h
  have diff := (im.const_mul (realPart β)).sub (re.const_mul W)
  have zero : realPart β*(D.re*a+D.im)-W*(D.re-D.im*a) = 0 := by
    have B := ((hasDerivAt_const v (0:ℝ)).congr_of_eventuallyEq e).deriv
    exact diff.deriv.symm.trans B
  have ne : d ≠ 0 := by
    have P := (saddleGraphAngle_spec hW hβ hv).2.2
    exact right_ne_zero_of_mul (ne_of_gt P)
  have ang : d = realPart β*D.re+W*D.im := by
    obtain ⟨X,Y⟩ := saddleParameterSlope_parts β v (δ v)
    change D.re = _ at X
    change D.im = _ at Y
    rw [X,Y]
    unfold d saddleGraphAngular
    ring
  change HasDerivAt T (Complex.normSq D/d) v
  convert dT using 1
  rw [Complex.normSq_apply]
  have rp := (realPart_pos hβ).ne'
  apply (div_eq_div_iff ne rp).2
  rw [ang]
  linear_combination D.im*zero

theorem saddleGraphTime_strictMono {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    StrictAntiOn (saddleGraphTime W β) (Iio 0) ∧ StrictMonoOn (saddleGraphTime W β) (Ioi 0) := by
  have sign (v : ℝ) (hv : v ≠ 0) :
      let D := 2*I*((Real.cos β:ℂ)-Complex.cosh (saddleGraphPoint W β v))
      let d := saddleGraphAngular W β v (saddleGraphAngle W β v)
      0 < Complex.normSq D ∧ 0 < v*d := by
    have p := (saddleGraphAngle_spec hW hβ hv).2.2
    have sd : Real.sinh v ≠ 0 := fun l => hv (Real.sinh_injective (l.trans Real.sinh_zero.symm))
    obtain ⟨s,sp,_⟩ := saddleSeam_spec hβ hv
    have r := (saddleGraphAngle_spec hW hβ hv).1
    have i : saddleGraphAngle W β v ∈ Ioo (0:ℝ) Real.pi := by
      rcases lt_or_gt_of_ne hv with h | h
      · rw [if_pos h] at r
        exact ⟨r.1,by linarith only [r.2,sp,Real.pi_pos]⟩
      · rw [if_neg (not_lt_of_ge h.le)] at r
        exact ⟨hβ.1.trans (s.trans r.1),r.2⟩
    change 0 < Complex.normSq _ ∧ _
    refine ⟨Complex.normSq_pos.mpr ?_,p⟩
    intro e
    have X := (saddleParameterSlope_parts β v (saddleGraphAngle W β v)).1
    change (2*I*((Real.cos β:ℂ)-Complex.cosh (saddleGraphPoint W β v))).re = _ at X
    rw [e,zero_re] at X
    exact (mul_ne_zero (mul_ne_zero (by norm_num) sd)
      (Real.sin_pos_of_pos_of_lt_pi i.1 i.2).ne') X.symm
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Iio _) (fun v hv =>
      (saddleGraphTime_deriv hW hβ (show v < 0 from hv).ne).continuousAt.continuousWithinAt)
    intro v hv
    rw [interior_Iio] at hv
    obtain ⟨np,d⟩ := sign v (show v < 0 from hv).ne
    rw [(saddleGraphTime_deriv hW hβ (show v < 0 from hv).ne).deriv]
    exact div_neg_of_pos_of_neg np ((mul_pos_iff_of_negative hv).mp d)
  · apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun v hv =>
      (saddleGraphTime_deriv hW hβ (show 0 < v from hv).ne').continuousAt.continuousWithinAt)
    intro v hv
    rw [interior_Ioi] at hv
    obtain ⟨np,d⟩ := sign v (show 0 < v from hv).ne'
    rw [(saddleGraphTime_deriv hW hβ (show 0 < v from hv).ne').deriv]
    exact div_pos np ((mul_pos_iff_of_pos_left hv).mp d)

end GLZ.PositivePhase
