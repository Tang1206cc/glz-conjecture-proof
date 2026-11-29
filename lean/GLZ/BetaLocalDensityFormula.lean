module

public import GLZ.BetaDensityLocal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The two real Jacobians give a single sum of the two derivative
values of the analytic inverse on opposite points of its disk. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter
open scoped Topology

noncomputable def betaRadiusSlope (g t : ℝ) : ℝ :=
  Real.exp (-t)/(2*stationaryScale g*betaLocalRadius g t)

theorem betaLocalRadius_derivative (g : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (betaLocalRadius g) (betaRadiusSlope g t) t := by
  let M := stationaryScale g
  have M₀ : 0 < M := zero_lt_one.trans_le (stationaryScale_ge_one g)
  have E : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have D := (((hasDerivAt_id t).neg.exp).const_sub 1).div_const M
  have h : HasDerivAt (fun v => (1-Real.exp (-v))/M) (Real.exp (-t)/M) t := by
    simpa only [Pi.neg_apply,id_eq,neg_one_mul,mul_neg,mul_one,neg_neg] using D
  have H := h.sqrt (div_pos E M₀).ne'
  change HasDerivAt (betaLocalRadius g) _ t at H
  convert H using 1
  change Real.exp (-t)/(2*M*betaLocalRadius g t) =
    (Real.exp (-t)/M)/(2*betaLocalRadius g t)
  ring

noncomputable def betaLocalDensityScale (g t : ℝ) : ℝ :=
  Real.exp (-t/2)/(2*stationaryScale g*betaLocalRadius g t*Real.cos (stationaryAngle g))

private theorem cosine_ratio {g t x : ℝ} (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hx' : angularTime g x = t) :
    Real.exp (-t)/Real.cos x =
      (Real.exp (-t/2)/Real.cos (stationaryAngle g))*Real.exp ((g/2)*betaDisplacement g x) := by
  let x₀ := stationaryAngle g
  obtain ⟨H₀,T₀,_⟩ := stationaryAngle_spec g
  have c₀ : 0 < Real.cos x₀ := Real.cos_pos_of_mem_Ioo H₀
  have cx := Real.cos_pos_of_mem_Ioo hx
  have sq : (betaStationary g)^2 < (1:ℝ)^2 := by
    rw [one_pow]
    exact sub_pos.mp (betaStationary_spec g).1
  have S : |betaStationary g| < 1 := by simpa only [abs_one] using sq_lt_sq.mp sq
  have sin₀ : Real.sin x₀ = betaStationary g :=
    Real.sin_arcsin (abs_lt.mp S).1.le (abs_lt.mp S).2.le
  have a : (t+g*betaDisplacement g x)/2 = Real.log (Real.cos x₀)-Real.log (Real.cos x) := by
    change angularTime g x₀ = 0 at T₀
    unfold angularTime at hx' T₀
    rw [sin₀] at T₀
    unfold betaDisplacement
    nlinarith only [hx',T₀]
  have B : Real.exp ((t+g*betaDisplacement g x)/2) = Real.cos x₀/Real.cos x := by
    rw [a,Real.exp_sub,Real.exp_log c₀,Real.exp_log cx]
  calc
    _ = (Real.exp (-t)/Real.cos x₀)*(Real.cos x₀/Real.cos x) := by
      field_simp [c₀.ne',cx.ne']
    _ = _ := by
      rw [← B,div_mul_eq_mul_div,← Real.exp_add,
        show -t+(t+g*betaDisplacement g x)/2 = -t/2+(g/2)*betaDisplacement g x by ring,
        Real.exp_add,div_mul_eq_mul_div]
      unfold x₀
      ring

private theorem branch_derivative_from_inverse {g t η : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (ht' : t ≤ 1/256) (hη : |η| ≤ 1)
    {α : ℝ → ℝ} {α' : ℝ} (dα : HasDerivAt α α' t)
    (hx : α t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (hx' : angularTime g (α t) = t)
    (heq : (fun v => (betaDisplacement g (α v):ℂ)) =ᶠ[𝓝 t]
      fun v => betaLocalInverse g ((η:ℂ)*(betaLocalRadius g v:ℂ))) :
    (α':ℂ) = (η:ℂ)*(betaLocalDensityScale g t:ℂ)*
      deriv (betaInverseExponential g) ((η:ℂ)*(betaLocalRadius g t:ℂ)) := by
  let x := α t
  let p := betaLocalRadius g t
  let q := (η:ℂ)*(p:ℂ)
  let w := betaLocalInverse g q
  obtain ⟨P,pU⟩ := betaLocalRadius_bounds g ht ht'
  have qp : ‖q‖ < 3504/10000 := by
    unfold q
    rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos P]
    exact ((mul_le_of_le_one_left P.le hη).trans pU).trans_lt (by norm_num)
  have xP : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  have zP : (Real.cos x:ℂ) ≠ 0 := ofReal_ne_zero.mpr xP.ne'
  have d₀ : HasDerivAt (fun u => (η:ℂ)*(betaLocalRadius g u:ℂ))
      ((η*betaRadiusSlope g t:ℝ):ℂ) t := by
    simpa only [← ofReal_mul] using (betaLocalRadius_derivative g ht).ofReal_comp.const_mul (η:ℂ)
  have d₁ : HasDerivAt (fun u => (betaDisplacement g (α u):ℂ)) ((Real.cos x*α':ℝ):ℂ) t :=
    (((Real.hasDerivAt_sin x).comp t dα).sub_const (betaStationary g)).ofReal_comp
  have d₂ := ((betaLocalInverse_derivative hg qp).comp t d₀).congr_of_eventuallyEq heq
  have eq : ((Real.cos x*α':ℝ):ℂ) =
      (betaLocalSlope g w)⁻¹*((η*betaRadiusSlope g t:ℝ):ℂ) := d₁.deriv.symm.trans d₂.deriv
  have wp : w = (betaDisplacement g x:ℂ) := heq.self_of_nhds.symm
  have v := (betaInverseExponential_derivative hg qp).deriv
  have ratio : betaRadiusSlope g t/Real.cos x =
      betaLocalDensityScale g t*Real.exp ((g/2)*betaDisplacement g x) := by
    let M := 2*stationaryScale g*p
    have E := cosine_ratio (g := g) hx hx'
    change Real.exp (-t)/M/Real.cos x =
      (Real.exp (-t/2)/(M*Real.cos (stationaryAngle g)))*Real.exp ((g/2)*betaDisplacement g x)
    calc
      _ = (Real.exp (-t)/Real.cos x)/M := by ring
      _ = _ := by rw [E]; ring
  calc
    _ = ((Real.cos x*α':ℝ):ℂ)/(Real.cos x:ℂ) := by
      rw [ofReal_mul,mul_comm,mul_div_cancel_right₀ _ zP]
    _ = (η:ℂ)*((betaRadiusSlope g t/Real.cos x:ℝ):ℂ)*(betaLocalSlope g w)⁻¹ := by
      rw [eq,ofReal_div,ofReal_mul]
      ring
    _ = _ := by
      rw [ratio,v]
      change _ = (η:ℂ)*(betaLocalDensityScale g t:ℂ)*
        (Complex.exp (((g/2:ℝ):ℂ)*w)*(betaLocalSlope g w)⁻¹)
      rw [wp]
      simp only [ofReal_mul,ofReal_exp]
      ring

theorem realBetaDensity_localFormula {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (h : t < 1/256) :
    let V := deriv (betaInverseExponential g)
    let p := betaLocalRadius g t
    (realBetaDensity g t:ℂ) = (betaLocalDensityScale g t:ℂ)*(V (p:ℂ)+V (-(p:ℂ))) := by
  have G : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith [hg.2]
  have T := (stationaryAngle_spec g).1
  obtain ⟨xl,tl⟩ := betaTimeLeft_spec G ht
  obtain ⟨xr,tr⟩ := betaTimeRight_spec G ht
  have U : ∀ᶠ v in 𝓝 t, v ∈ Ioo (0:ℝ) (1/256) := isOpen_Ioo.mem_nhds ⟨ht,h⟩
  have EL : (fun v => (betaDisplacement g (betaTimeLeft g v):ℂ)) =ᶠ[𝓝 t]
      fun v => betaLocalInverse g (((-1:ℝ):ℂ)*(betaLocalRadius g v:ℂ)) := U.mono fun v hv => by
    simpa only [ofReal_neg,ofReal_one,neg_mul,one_mul] using (betaTime_localInverse hg hv.1 hv.2.le).1
  have ER : (fun v => (betaDisplacement g (betaTimeRight g v):ℂ)) =ᶠ[𝓝 t]
      fun v => betaLocalInverse g (((1:ℝ):ℂ)*(betaLocalRadius g v:ℂ)) := U.mono fun v hv => by
    simpa only [ofReal_one,one_mul] using (betaTime_localInverse hg hv.1 hv.2.le).2
  have a := branch_derivative_from_inverse hg ht h.le (by norm_num : |(-1:ℝ)| ≤ 1)
    (betaTimeLeft_derivative G ht) ⟨xl.1,xl.2.trans T.2⟩ tl EL
  have b := branch_derivative_from_inverse hg ht h.le (by norm_num : |(1:ℝ)| ≤ 1)
    (betaTimeRight_derivative G ht) ⟨T.1.trans xr.1,xr.2⟩ tr ER
  dsimp only
  rw [realBetaDensity,ofReal_sub,a,b]
  simp only [ofReal_one,ofReal_neg,one_mul,neg_mul]
  ring

end GLZ.WaveNodes
