module

public import GLZ.ExteriorGamma
public import GLZ.DoubleGammaKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! The normalized reflected node is the mixed moment of the entire
double Gamma kernel on a neighborhood of the origin. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set MeasureTheory
open scoped Set

private theorem pow_translate {x : ℝ} (hx : 0 < x) (m : ℕ) (w : ℂ) :
    (x:ℂ)^((m:ℂ)-w) = (x:ℂ)^m*Complex.exp (-(Real.log x:ℂ)*w) := by
  have nx : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [sub_eq_add_neg,cpow_add _ _ nx,cpow_natCast,cpow_def_of_ne_zero nx,
    ← ofReal_log hx.le,mul_neg,neg_mul]

theorem normalizedNode_double_moment {a : ℝ} (ha : 1 < a) (m : ℕ) (z : ℂ)
    (h₁ : 0 < (1-((a:ℂ)-1)*z).re) (h₂ : 0 < (1+(1-(a:ℂ)⁻¹)*z).re) :
    (m.factorial:ℂ)^2*Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
      ∫ p in (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)),
        ((p.1:ℂ)^m*Complex.exp (-(p.1:ℂ)))*((p.2:ℂ)^m*Complex.exp (-(p.2:ℂ)))*
          doubleKernel (a-1) (1-a⁻¹) p.1 p.2 z ∂((volume:Measure ℝ).prod volume) := by
  let A := ((a:ℂ)-1)*z
  let B := (1-(a:ℂ)⁻¹)*z
  let f (t : ℝ) := (t:ℂ)^((m:ℂ)-A)*Complex.exp (-(t:ℂ))
  let g (t : ℝ) := (t:ℂ)^((m:ℂ)+B)*Complex.exp (-(t:ℂ))
  let D := Gamma (1-A)*Gamma (1+B)
  let S := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have h := normalizedNode_gamma_moment ha m z h₁ h₂
  have eA : -((a:ℂ)-1)*z = -A := by dsimp only [A]; rw [neg_mul]
  dsimp only at h
  simp only [eA,← sub_eq_add_neg] at h
  change (m.factorial:ℂ)^2*Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
    ((∫ t in Ioi (0:ℝ), f t)*(∫ t in Ioi (0:ℝ), g t))/D at h
  rw [h]
  symm
  calc
    _ = ∫ p in S, f p.1*g p.2/D ∂((volume:Measure ℝ).prod volume) := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
      intro p hp
      have px : 0 < p.1 := hp.1
      have py : 0 < p.2 := hp.2
      have e (t : ℝ) : (t:ℂ)^((m:ℂ)+B) = (t:ℂ)^((m:ℂ)-(-B)) := by rw [sub_neg_eq_add]
      dsimp only [f,g]
      rw [pow_translate px m A,e,pow_translate py m (-B)]
      simp only [doubleKernel,gammaFactor,ofReal_sub,ofReal_one,ofReal_inv,← show A = ((a:ℂ)-1)*z from rfl,
        ← show B = (1-(a:ℂ)⁻¹)*z from rfl,D,sub_neg_eq_add,div_eq_mul_inv,mul_inv_rev]
      ring
    _ = _ := by rw [integral_div,setIntegral_prod_mul]

end GLZ.ExteriorGamma
