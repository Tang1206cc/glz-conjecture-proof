module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.DenselyOrdered

/-! A Wronskian comparison for the modified Bessel equation after replacing
the radius by its square. Boundary limits determine the two coefficients. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter
open scoped Topology

def satisfiesBesselEquation (ν : ℝ) (f f' : ℝ → ℝ) : Prop :=
  ∀ x > 0, HasDerivAt f (f' x) x ∧ HasDerivAt f' (((ν-1)*f' x+f x)/x) x

private theorem constant_of_derivative_zero {f : ℝ → ℝ} (df : ∀ x > 0, HasDerivAt f 0 x)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ioi (0:ℝ))
    (f' := fun _ => 0) (C := 0) (fun x hx => (df x hx).hasDerivWithinAt)
    (fun _ _ => by simp) (convex_Ioi _) (show y ∈ Ioi (0:ℝ) from hy) (show x ∈ Ioi (0:ℝ) from hx)
  simp only [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  exact h

private theorem besselWronskian_value {ν : ℝ} (hν : ν < 1) {f f' g g' : ℝ → ℝ}
    (hf : satisfiesBesselEquation ν f f') (hg : satisfiesBesselEquation ν g g')
    {a a' b b' : ℝ}
    (fa : Tendsto f (𝓝[>] 0) (𝓝 a))
    (fa' : Tendsto f' (𝓝[>] 0) (𝓝 a'))
    (gb : Tendsto g (𝓝[>] 0) (𝓝 b))
    (gb' : Tendsto (fun x : ℝ => x^(1-ν)*g' x) (𝓝[>] 0) (𝓝 b')) :
    ∀ x > 0, x^(1-ν)*(g' x*f x-g x*f' x) = b'*a := by
  let W (x : ℝ) := x^(1-ν)*(g' x*f x-g x*f' x)
  have dW (x : ℝ) (hx : 0 < x) : HasDerivAt W 0 x := by
    obtain ⟨dF,dF'⟩ := hf x hx
    obtain ⟨dG,dG'⟩ := hg x hx
    have p : HasDerivAt (fun t : ℝ => t^(1-ν)) ((1-ν)*x^(-ν)) x := by
      have e := (hasDerivAt_id x).rpow_const (p := 1-ν) (Or.inl (show x ≠ 0 from hx.ne'))
      simpa only [id_eq,one_mul,mul_one,show 1-ν-1 = -ν by ring] using e
    have d := p.mul ((dG'.mul dF).sub (dG.mul dF'))
    change HasDerivAt W _ x at d
    convert d using 1
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [show 1-ν = -ν+1 by ring,Real.rpow_add hx,Real.rpow_one]
    field_simp [hx.ne'] <;> ring
  have lim₀ : Tendsto (fun x : ℝ => x^(1-ν)) (𝓝[>] 0) (𝓝 0) := by
    have e := (Real.continuousAt_rpow_const 0 (1-ν) (Or.inr (sub_nonneg.mpr hν.le))).continuousWithinAt
      (s := Ioi (0:ℝ))
    simpa only [ContinuousWithinAt,Real.zero_rpow (sub_ne_zero.mpr hν.ne')] using e
  have L : Tendsto W (𝓝[>] 0) (𝓝 (b'*a)) := by
    have h := (gb'.mul fa).sub ((lim₀.mul gb).mul fa')
    simpa only [W,mul_sub,mul_assoc,zero_mul,sub_zero] using h
  intro x hx
  have E : W =ᶠ[𝓝[>] (0:ℝ)] fun _ => W x := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact constant_of_derivative_zero dW hy hx
  exact tendsto_nhds_unique tendsto_const_nhds (L.congr' E)

/-- For the two normalized Frobenius solutions and any third solution,
the boundary data at zero fix the coefficients of the third solution. -/
theorem bessel_frobenius_connection {ν : ℝ} (hν : ν ∈ Ioo (0:ℝ) 1)
    {F F' G G' H H' : ℝ → ℝ} {b₀ b₁ ℓ : ℝ}
    (hF : satisfiesBesselEquation ν F F') (hG : satisfiesBesselEquation ν G G')
    (hH : satisfiesBesselEquation ν H H')
    (Fp : ∀ x > 0, 0 < F x)
    (F₀ : Tendsto F (𝓝[>] 0) (𝓝 1)) (F'₀ : Tendsto F' (𝓝[>] 0) (𝓝 ℓ))
    (G₀ : Tendsto G (𝓝[>] 0) (𝓝 0))
    (G'₀ : Tendsto (fun x : ℝ => x^(1-ν)*G' x) (𝓝[>] 0) (𝓝 ν))
    (H₀ : Tendsto H (𝓝[>] 0) (𝓝 b₀))
    (H'₀ : Tendsto (fun x : ℝ => x^(1-ν)*H' x) (𝓝[>] 0) (𝓝 b₁)) :
    ∀ x > 0, H x = b₀*F x+(b₁/ν)*G x := by
  let c := b₁/ν
  let Y (x : ℝ) := (H x-c*G x)/F x
  have cν : c*ν = b₁ := div_mul_cancel₀ _ hν.1.ne'
  have dY (x : ℝ) (hx : 0 < x) : HasDerivAt Y 0 x := by
    have wrG := besselWronskian_value hν.2 hF hG F₀ F'₀ G₀ G'₀ x hx
    have wrH := besselWronskian_value hν.2 hF hH F₀ F'₀ H₀ H'₀ x hx
    have D := (((hH x hx).1).sub (((hG x hx).1).const_mul c)).div ((hF x hx).1) (Fp x hx).ne'
    convert D using 1
    symm
    simp only [Pi.sub_apply]
    apply (div_eq_iff (pow_ne_zero 2 (Fp x hx).ne')).mpr
    rw [zero_mul]
    apply (mul_eq_zero.mp ?_).resolve_left (Real.rpow_pos_of_pos hx (1-ν)).ne'
    linear_combination wrH-c*wrG-cν
  have L : Tendsto Y (𝓝[>] 0) (𝓝 b₀) := by
    have e := (H₀.sub (G₀.const_mul c)).div F₀ one_ne_zero
    change Tendsto Y (𝓝[>] 0) (𝓝 ((b₀-c*0)/1)) at e
    simpa only [mul_zero,sub_zero,div_one] using e
  intro x hx
  have E : Y =ᶠ[𝓝[>] (0:ℝ)] fun _ => Y x := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact constant_of_derivative_zero dY hy hx
  have X := tendsto_nhds_unique tendsto_const_nhds (L.congr' E)
  have P := (div_eq_iff (Fp x hx).ne').mp X
  change H x-c*G x = b₀*F x at P
  linear_combination P

end GLZ.WaveNodes
