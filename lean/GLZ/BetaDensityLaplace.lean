module

public import GLZ.BetaDensity
public import GLZ.BetaDecay
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The two inverse branches give a single real Laplace density, including
the boundary of the right half-plane. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory

private theorem branchLaplace {g : ℝ} (u : ℂ) {inv : ℝ → ℝ} {J : Set ℝ}
    (im : inv '' Ioi 0 = J)
    (spec : ∀ t > 0, angularTime g (inv t) = t)
    (d : ∀ t > 0, HasDerivAt inv (angularSlope g (inv t))⁻¹ t)
    (hF : IntegrableOn (fun x => Complex.exp (-(angularTime g x:ℂ)*u)) J) :
    let f := fun t : ℝ => |(angularSlope g (inv t))⁻¹| • Complex.exp (-(t:ℂ)*u)
    IntegrableOn f (Ioi 0) ∧
      (∫ x in J, Complex.exp (-(angularTime g x:ℂ)*u)) = ∫ t in Ioi 0, f t := by
  let F := fun x : ℝ => Complex.exp (-(angularTime g x:ℂ)*u)
  have inj : InjOn inv (Ioi (0:ℝ)) := by
    intro t ht r hr e
    rw [← spec t ht,← spec r hr,e]
  have ed (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :=
    (d t ht).hasDerivWithinAt (s := Ioi 0)
  have int := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi ed inj F
  have eq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi ed inj F
  rw [im] at int eq
  have A : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      |(angularSlope g (inv t))⁻¹| • F (inv t) =
        |(angularSlope g (inv t))⁻¹| • Complex.exp (-(t:ℂ)*u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with t ht
    unfold F
    rw [spec t ht]
  exact ⟨(integrable_congr A).mp (int.mp hF),eq.trans (integral_congr_ae A)⟩

/-- The exact Laplace density is integrable even when the parameter is
purely imaginary. -/
theorem centeredBeta_density {g : ℝ} (hg : |g| ≤ 1) {u : ℂ} (hu : 0 ≤ u.re) :
    let f := fun t : ℝ => (realBetaDensity g t:ℂ)*Complex.exp (-(t:ℂ)*u)
    IntegrableOn f (Ioi 0) ∧ centeredBeta g u = ∫ t in Ioi 0, f t := by
  let a := -(Real.pi/2)
  let b := Real.pi/2
  let c := stationaryAngle g
  let F (x : ℝ) := Complex.exp (-(angularTime g x:ℂ)*u)
  have C : c ∈ Ioo a b := (stationaryAngle_spec g).1
  have I : IntegrableOn F (Ioo a b) := angular_exp_integrable g hu
  have I₁ : IntegrableOn F (Ioo a c) := I.mono_set (fun _ hx => ⟨hx.1,hx.2.trans C.2⟩)
  have I₂ : IntegrableOn F (Ioo c b) := I.mono_set (fun _ hx => ⟨C.1.trans hx.1,hx.2⟩)
  have Lt := branchLaplace u (betaTimeLeft_image hg) (fun _ ht => (betaTimeLeft_spec hg ht).2)
    (fun _ ht => betaTimeLeft_derivative hg ht) I₁
  have Rt := branchLaplace u (betaTimeRight_image hg) (fun _ ht => (betaTimeRight_spec hg ht).2)
    (fun _ ht => betaTimeRight_derivative hg ht) I₂
  dsimp only at Lt Rt
  have split : (∫ x in Ioo a b, F x) =
      (∫ x in Ioo a c, F x)+(∫ x in Ioo c b, F x) := by
    have rep {x y : ℝ} (h : x ≤ y) :
        (∫ t in Ioo x y, F t) = ∫ t in x..y, F t := by
      rw [intervalIntegral.integral_of_le h,integral_Ioc_eq_integral_Ioo]
    rw [rep (C.1.trans C.2).le,rep C.1.le,rep C.2.le]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le C.1.le).mpr I₁)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le C.2.le).mpr I₂)).symm
  have e : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      |(angularSlope g (betaTimeLeft g t))⁻¹| • Complex.exp (-(t:ℂ)*u)+
        |(angularSlope g (betaTimeRight g t))⁻¹| • Complex.exp (-(t:ℂ)*u) =
          (realBetaDensity g t:ℂ)*Complex.exp (-(t:ℂ)*u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with t ht
    obtain ⟨hl,_⟩ := betaTimeLeft_spec hg ht
    obtain ⟨hr,_⟩ := betaTimeRight_spec hg ht
    have s₁ : angularSlope g (betaTimeLeft g t) < 0 := by
      rw [← (stationaryAngle_spec g).2.2]
      exact angularSlope_strictMono hg ⟨hl.1,hl.2.trans C.2⟩ C hl.2
    have s₂ : 0 < angularSlope g (betaTimeRight g t) := by
      rw [← (stationaryAngle_spec g).2.2]
      exact angularSlope_strictMono hg C ⟨C.1.trans hr.1,hr.2⟩ hr.1
    rw [realBetaDensity,abs_of_neg (inv_lt_zero'.mpr s₁),abs_of_pos (inv_pos.mpr s₂)]
    rw [Complex.real_smul,Complex.real_smul,← add_mul,← ofReal_add,neg_add_eq_sub]
  refine ⟨(integrable_congr e).mp (Lt.1.add Rt.1),?_⟩
  rw [centeredBeta_angular g hu]
  change (∫ x in Ioo a b, F x) = _
  rw [split,Lt.2,Rt.2,← integral_add Lt.1 Rt.1]
  exact integral_congr_ae e

end GLZ.WaveNodes
