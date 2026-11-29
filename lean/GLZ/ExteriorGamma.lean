module

public import GLZ.ReflectedCoefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The exact Gamma product for reversed nodes. The positivity hypotheses
on the real parts keep the formulas in the domain of the Euler integrals. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Finset Complex
open MeasureTheory Set

private noncomputable def linearProduct (m : ℕ) (z : ℂ) :=
  ∏ j ∈ range m, (1+z/((j:ℂ)+1))

private theorem linearProduct_gamma {z : ℂ} (hz : 0 < (1+z).re) (m : ℕ) :
    linearProduct m z * Gamma (1+z) * (m.factorial:ℂ) = Gamma (1+z+m) := by
  induction m with
  | zero => simp [linearProduct]
  | succ m ih =>
    have base : 0 < (1+z+(m:ℂ)).re := by
      rw [add_re, natCast_re]
      positivity
    have bn : 1+z+(m:ℂ) ≠ 0 := fun h => base.ne' (by rw [h, zero_re])
    have mp : ((m:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    have split : linearProduct (m+1) z = linearProduct m z*(1+z/((m:ℂ)+1)) :=
      prod_range_succ _ _
    have factor : (1+z/((m:ℂ)+1))*((m:ℂ)+1) = 1+z+m := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ mp]
      ring
    simp only [split, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    calc
      _ = (linearProduct m z * Gamma (1+z) * (m.factorial:ℂ)) *
          ((1+z/((m:ℂ)+1))*((m:ℂ)+1)) := by ring
      _ = _ := by rw [ih, factor, show 1+z+((m:ℂ)+1) = (1+z+m)+1 by ring,
        Gamma_add_one _ bn, mul_comm]

private theorem factor_eval {a : ℝ} (ha : 1 < a) (j : ℕ) (z : ℂ) :
    Polynomial.aeval z (normalizedFactor (a/(a-1)^2) ((j:ℝ)+1)) =
      (1+(-((a:ℂ)-1)*z)/((j:ℂ)+1))*(1+((1-(a:ℂ)⁻¹)*z)/((j:ℂ)+1)) := by
  simp only [normalizedFactor, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, show algebraMap ℝ ℂ = Complex.ofRealHom from rfl,
    show ∀ t : ℝ, Complex.ofRealHom t = (t:ℂ) from fun _ => rfl]
  push_cast
  have ap : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have a1 : (a:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ha.ne')
  have jp : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp [ap, a1, jp]
  ring

/-- Reverse-node values divided by the two factorial normalizers, expressed
as a quotient of four Gamma functions. -/
theorem normalizedNode_gamma {a : ℝ} (ha : 1 < a) (m : ℕ) (z : ℂ)
    (h₁ : 0 < (1-((a:ℂ)-1)*z).re) (h₂ : 0 < (1+(1-(a:ℂ)⁻¹)*z).re) :
    Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
      (Gamma (1-((a:ℂ)-1)*z+m)*Gamma (1+(1-(a:ℂ)⁻¹)*z+m)) /
      (Gamma (1-((a:ℂ)-1)*z)*Gamma (1+(1-(a:ℂ)⁻¹)*z)*(m.factorial:ℂ)^2) := by
  let u := -((a:ℂ)-1)*z
  let v := (1-(a:ℂ)⁻¹)*z
  have e : (1:ℂ)+u = 1-((a:ℂ)-1)*z := by dsimp [u]; ring
  have up : 0 < (1+u).re := by simpa only [e] using h₁
  have vp : 0 < (1+v).re := h₂
  have E : Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
      linearProduct m u*linearProduct m v := by
    rw [normalizedNode, map_prod, linearProduct, linearProduct, ← prod_mul_distrib]
    exact prod_congr rfl (fun j _ => factor_eval ha j z)
  rw [E, ← e]
  change _ = (Gamma (1+u+m)*Gamma (1+v+m))/
    (Gamma (1+u)*Gamma (1+v)*(m.factorial:ℂ)^2)
  rw [← linearProduct_gamma up m, ← linearProduct_gamma vp m]
  have nonzero : Gamma (1+u)*Gamma (1+v)*(m.factorial:ℂ)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos up) (Gamma_ne_zero_of_re_pos vp))
      (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero m))
  apply (eq_div_iff nonzero).mpr
  ring

private theorem moment_integral {u : ℂ} (hu : 0 < (1+u).re) (m : ℕ) :
    Gamma (1+u+m) = ∫ t : ℝ in Ioi 0, (t:ℂ)^((m:ℂ)+u)*Complex.exp (-(t:ℂ)) := by
  have hp : 0 < (1+u+(m:ℂ)).re := by
    rw [add_re, natCast_re]
    positivity
  rw [Gamma_eq_integral hp, GammaIntegral]
  simp_rw [show (1+u+(m:ℂ))-1 = (m:ℂ)+u by ring, ofReal_exp, ofReal_neg,
    mul_comm (Complex.exp _)]

/-- Exact product of the two Euler integrals after the factorial
normalizers cancel. This is the coefficient identity before interchanging
the exterior series with integration. -/
theorem normalizedNode_gamma_moment {a : ℝ} (ha : 1 < a) (m : ℕ) (z : ℂ)
    (h₁ : 0 < (1-((a:ℂ)-1)*z).re) (h₂ : 0 < (1+(1-(a:ℂ)⁻¹)*z).re) :
    let u := -((a:ℂ)-1)*z
    let v := (1-(a:ℂ)⁻¹)*z
    (m.factorial:ℂ)^2*Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
      ((∫ t : ℝ in Ioi 0, (t:ℂ)^((m:ℂ)+u)*Complex.exp (-(t:ℂ)))*
       (∫ t : ℝ in Ioi 0, (t:ℂ)^((m:ℂ)+v)*Complex.exp (-(t:ℂ)))) /
      (Gamma (1+u)*Gamma (1+v)) := by
  let u := -((a:ℂ)-1)*z
  let v := (1-(a:ℂ)⁻¹)*z
  have e : (1:ℂ)+u = 1-((a:ℂ)-1)*z := by dsimp [u]; ring
  have up : 0 < (1+u).re := by rwa [e]
  have vp : 0 < (1+v).re := h₂
  have fac : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  change (m.factorial:ℂ)^2*Polynomial.aeval z (normalizedNode (a/(a-1)^2) m) =
    ((∫ t : ℝ in Ioi 0, (t:ℂ)^((m:ℂ)+u)*Complex.exp (-(t:ℂ)))*
     (∫ t : ℝ in Ioi 0, (t:ℂ)^((m:ℂ)+v)*Complex.exp (-(t:ℂ)))) /
    (Gamma (1+u)*Gamma (1+v))
  have eq := normalizedNode_gamma ha m z h₁ h₂
  rw [← e] at eq
  change _ = _ / (Gamma (1+u)*Gamma (1+v)*(m.factorial:ℂ)^2) at eq
  rw [eq, ← moment_integral up, ← moment_integral vp]
  field_simp [fac, Gamma_ne_zero_of_re_pos up, Gamma_ne_zero_of_re_pos vp]
  simp only [v, one_div]

end GLZ.ExteriorGamma
