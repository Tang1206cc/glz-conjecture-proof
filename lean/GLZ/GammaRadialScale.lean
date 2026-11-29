module

public import GLZ.GammaExpectation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact conversion between a radial integral with a real rate and a
Gamma expectation at the unit rate. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

noncomputable def radialMass (N : ℕ) (W : ℝ) : ℝ := Real.Gamma ((N:ℝ)+1)/W^(N+1)

theorem radialMass_pos (N : ℕ) {W : ℝ} (hW : 0 < W) : 0 < radialMass N W := by
  unfold radialMass
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (pow_pos hW _)

theorem integral_radial_eq {W : ℝ} (hW : 0 < W) (N : ℕ) (F : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), (t^N*Real.exp (-W*t))*F t) =
      radialMass N W*(∫ u in Ioi (0:ℝ), density ((N:ℝ)+1) u*F (u/W)) := by
  let G (u : ℝ) := (u/W)^N*Real.exp (-u)*F (u/W)
  let H (u : ℝ) := density ((N:ℝ)+1) u*F (u/W)
  let C := Real.Gamma ((N:ℝ)+1)/W^N
  have e (t : ℝ) : G (W*t) = (t^N*Real.exp (-W*t))*F t := by
    unfold G
    rw [mul_div_cancel_left₀ _ hW.ne',neg_mul]
  have q (u : ℝ) : G u = C*H u := by
    unfold G C H density
    rw [add_sub_cancel_right,Real.rpow_natCast,div_pow]
    field_simp [hW.ne',(Real.Gamma_pos_of_pos (show (0:ℝ) < (N:ℝ)+1 by positivity)).ne'] <;> ring
  simp_rw [← e]
  rw [integral_comp_mul_left_Ioi G 0 hW,mul_zero,smul_eq_mul]
  have I : (∫ u in Ioi (0:ℝ), G u) = C*(∫ u in Ioi (0:ℝ), H u) := by
    simp_rw [q]
    rw [integral_const_mul]
  rw [I,← mul_assoc,show W⁻¹*C = radialMass N W by unfold C radialMass; rw [pow_succ]; ring]

theorem integrableOn_radial_of_unit {W : ℝ} (hW : 0 < W) (N : ℕ) (F : ℝ → ℝ)
    (h : IntegrableOn (fun u => density ((N:ℝ)+1) u*F (u/W)) (Ioi 0)) :
    IntegrableOn (fun t => (t^N*Real.exp (-W*t))*F t) (Ioi 0) := by
  let G (u : ℝ) := (u/W)^N*Real.exp (-u)*F (u/W)
  have q (u : ℝ) : G u = (Real.Gamma ((N:ℝ)+1)/W^N)*(density ((N:ℝ)+1) u*F (u/W)) := by
    unfold G density
    rw [add_sub_cancel_right,Real.rpow_natCast,div_pow]
    field_simp [hW.ne',(Real.Gamma_pos_of_pos (show (0:ℝ) < (N:ℝ)+1 by positivity)).ne'] <;> ring
  have iG : IntegrableOn G (Ioi 0) := (h.const_mul _).congr (Filter.Eventually.of_forall (fun u => (q u).symm))
  have I := (integrableOn_Ioi_comp_mul_left_iff G 0 hW).mpr (by simpa only [mul_zero] using iG)
  apply I.congr (Filter.Eventually.of_forall fun t => ?_)
  change G (W*t) = _
  unfold G
  rw [mul_div_cancel_left₀ _ hW.ne',neg_mul]

end GLZ.GammaExpectation
