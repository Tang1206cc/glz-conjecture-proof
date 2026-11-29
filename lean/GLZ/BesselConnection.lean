module

public import GLZ.BesselCoshIntegral
public import GLZ.BesselConnectionReal
public import GLZ.BesselOrderAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The real Frobenius identity extends first in order and then in
argument. Multiplication by the sine removes the division at integer order. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter
open scoped Topology

local notation "Q" => Complex.regularizedHGFun

noncomputable def besselConnectionRhs (ν z : ℂ) : ℂ :=
  (Real.pi:ℂ)*((z/2)^(-ν)*Q 0 {1-ν} ((z/2)^2)-(z/2)^ν*Q 0 {1+ν} ((z/2)^2))

private theorem frequently_real_interval (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ᶠ z : ℂ in 𝓝[≠] (a:ℂ), ∃ x ∈ Ioo a (a+2*d), z = (x:ℂ) := by
  let x (n : ℕ) := a+d/((n:ℝ)+1)
  have p (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have X (n : ℕ) : x n ∈ Ioo a (a+2*d) := by
    have b : d/((n:ℝ)+1) ≤ d := div_le_self hd.le
      (by linarith only [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n])
    refine ⟨lt_add_of_pos_right _ (div_pos hd (p n)),?_⟩
    unfold x
    linarith only [b,hd]
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_natCast_atTop_atTop |>.congr
      (fun n => add_comm _ _)
  have z : Tendsto x atTop (𝓝 a) := by
    have L := (tendsto_inv_atTop_zero.comp t).const_mul d
    have H := (tendsto_const_nhds (x := a) (f := atTop)).add L
    simpa only [x,div_eq_mul_inv,mul_zero,add_zero,Function.comp_apply] using H
  have Z : Tendsto (fun n : ℕ => (x n:ℂ)) atTop (𝓝[≠] (a:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨continuous_ofReal.continuousAt.tendsto.comp z,?_⟩
    exact Eventually.of_forall (fun n e => (X n).1.ne' (ofReal_injective e))
  exact Z.frequently (Eventually.of_forall (fun n => ⟨x n,X n,rfl⟩)).frequently

private theorem besselConnection_ofReal {ν x : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    Complex.sin ((Real.pi:ℂ)*(ν:ℂ))*besselCoshIntegral (ν:ℂ) (x:ℂ) =
      besselConnectionRhs (ν:ℂ) (x:ℂ) := by
  let v := x/2
  have vp : 0 < v := by unfold v; positivity
  have h := bessel_exponential_series_connection hν (pow_pos vp 2)
  have sp : 0 < Real.sin (Real.pi*ν) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hν.1) (by nlinarith only [mul_lt_mul_of_pos_left hν.2 Real.pi_pos])
  have V : v^(-ν)*v^ν = 1 := by rw [← Real.rpow_add vp,neg_add_cancel,Real.rpow_zero]
  have V₂ : (v^2)^ν = v^ν*v^ν := by
    rw [← Real.rpow_natCast,← Real.rpow_mul vp.le]
    rw [show ((2:ℕ):ℝ)*ν = ν+ν by norm_num; ring,Real.rpow_add vp]
  have E : Real.sin (Real.pi*ν)*(v^(-ν)*besselExponentialIntegral ν (v^2)) =
      Real.pi*(v^(-ν)*realBesselSeries (1-ν) (v^2)-v^ν*realBesselSeries (1+ν) (v^2)) := by
    rw [h,V₂]
    calc
      _ = Real.pi*(v^(-ν)*realBesselSeries (1-ν) (v^2)-
          (v^(-ν)*v^ν)*(v^ν*realBesselSeries (1+ν) (v^2))) := by
        field_simp [sp.ne'] <;> ring
      _ = _ := by rw [V,one_mul]
  rw [besselCoshIntegral_ofReal ν hx]
  unfold besselConnectionRhs
  have C : (x:ℂ)/2 = (v:ℂ) := by simp [v]
  rw [C,← ofReal_neg,← ofReal_cpow vp.le,← ofReal_cpow vp.le,← ofReal_pow,
    ← ofReal_one,← ofReal_sub,← ofReal_add,besselSeries_ofReal,besselSeries_ofReal]
  simpa only [v,ofReal_mul,ofReal_sub,ofReal_sin] using congrArg Complex.ofReal E

private theorem besselConnection_order (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Complex.sin ((Real.pi:ℂ)*ν)*besselCoshIntegral ν (x:ℂ) = besselConnectionRhs ν (x:ℂ) := by
  let f (s : ℂ) := Complex.sin ((Real.pi:ℂ)*s)*besselCoshIntegral s (x:ℂ)
  let g (s : ℂ) := besselConnectionRhs s (x:ℂ)
  let v := (x:ℂ)/2
  have hV : v ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    rw [show v = ((x/2:ℝ):ℂ) by simp [v],ofReal_re]
    positivity
  have af : AnalyticOnNhd ℂ f univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    intro s _
    exact ((by fun_prop : DifferentiableAt ℂ (fun s => Complex.sin ((Real.pi:ℂ)*s)) s).mul
      (besselCoshIntegral_differentiable_order (by simpa only [ofReal_re] using hx) s)).differentiableWithinAt
  have ag : AnalyticOnNhd ℂ g univ := by
    have hQ : AnalyticOnNhd ℂ (fun w : ℂ => Q 0 {w} (v^2)) univ :=
      (besselSeries_differentiable_order (v^2)).differentiableOn.analyticOnNhd isOpen_univ
    intro s _
    have Ql := (hQ (1-s) (mem_univ _)).comp (analyticAt_const.sub analyticAt_id)
    have Qr := (hQ (1+s) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)
    have Pl : AnalyticAt ℂ (fun y : ℂ => v^(-y)) s :=
      analyticAt_const.cpow analyticAt_id.neg hV
    have Pr : AnalyticAt ℂ (fun y : ℂ => v^y) s :=
      analyticAt_const.cpow analyticAt_id hV
    exact (analyticAt_const (v := (Real.pi:ℂ))).mul ((Pl.mul Ql).sub (Pr.mul Qr))
  have eq : ∃ᶠ s : ℂ in 𝓝[≠] (((1/2:ℝ):ℂ)), f s = g s := by
    apply (frequently_real_interval (1/2:ℝ) (d := 1/8) (by norm_num)).mono
    rintro s ⟨y,hy,rfl⟩
    exact besselConnection_ofReal
      ⟨(by norm_num : (0:ℝ) < 1/2).trans hy.1,hy.2.trans (by norm_num)⟩ hx
  exact af.eqOn_of_preconnected_of_frequently_eq ag isPreconnected_univ (mem_univ _) eq (mem_univ ν)

theorem bessel_connection (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    Complex.sin ((Real.pi:ℂ)*ν)*besselCoshIntegral ν z = besselConnectionRhs ν z := by
  let D : Set ℂ := {w | 0 < w.re}
  let f (w : ℂ) := Complex.sin ((Real.pi:ℂ)*ν)*besselCoshIntegral ν w
  let g (w : ℂ) := besselConnectionRhs ν w
  have Dopen : IsOpen D := isOpen_lt continuous_const continuous_re
  have Dconvex : Convex ℝ D :=
    convex_halfSpace_gt (f := Complex.re) ⟨Complex.add_re,by intro a w; exact Complex.smul_re a w⟩ 0
  have af : AnalyticOnNhd ℂ f D := by
    apply DifferentiableOn.analyticOnNhd _ Dopen
    intro w (hw : 0 < w.re)
    exact ((besselCoshIntegral_differentiable_argument ν hw).const_mul
      (Complex.sin ((Real.pi:ℂ)*ν))).differentiableWithinAt
  have ag : AnalyticOnNhd ℂ g D := by
    intro w (hw : 0 < w.re)
    have V : AnalyticAt ℂ (fun u : ℂ => u/2) w := analyticAt_id.div analyticAt_const (by norm_num)
    have vp : (w/2).re > 0 := by
      rw [div_eq_mul_inv,← ofReal_ofNat,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      positivity
    have W : w/2 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl vp)
    have A := V.cpow (analyticAt_const (v := -ν)) W
    have B := V.cpow (analyticAt_const (v := ν)) W
    let H (u : ℂ) := (u/2)^2
    have p : AnalyticAt ℂ H w := V.pow 2
    have L := (analyticAt_regularizedHGFun_zero (b := {1-ν}) (H w)).comp (f := H) p
    have R := (analyticAt_regularizedHGFun_zero (b := {1+ν}) (H w)).comp (f := H) p
    exact (analyticAt_const (v := (Real.pi:ℂ))).mul ((A.mul L).sub (B.mul R))
  have e : ∃ᶠ w : ℂ in 𝓝[≠] (1:ℂ), f w = g w := by
    have E : ∃ᶠ w : ℂ in 𝓝[≠] ((1:ℝ):ℂ), f w = g w := by
      apply (frequently_real_interval (1:ℝ) (d := 1/4) (by norm_num)).mono
      rintro w ⟨x,hx,rfl⟩
      exact besselConnection_order ν (zero_lt_one.trans hx.1)
    simpa only [ofReal_one] using E
  exact af.eqOn_of_preconnected_of_frequently_eq ag Dconvex.isPreconnected
    (by change 0 < (1:ℂ).re; simp) e hz

end GLZ.WaveNodes
