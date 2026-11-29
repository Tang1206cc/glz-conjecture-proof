module

public import GLZ.BetaMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The real time coordinate has two strictly monotone branches.
Its first two derivatives determine the density on each branch. -/

@[expose] public section

namespace GLZ.WaveNodes

open Real Set

noncomputable def angularTime (g x : ℝ) : ℝ :=
  betaPeak g-g*Real.sin x-2*Real.log (Real.cos x)

noncomputable def angularSlope (g x : ℝ) : ℝ :=
  2*Real.tan x-g*Real.cos x

noncomputable def stationaryAngle (g : ℝ) : ℝ :=
  Real.arcsin (betaStationary g)

theorem angularTime_derivative (g : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    HasDerivAt (angularTime g) (angularSlope g x) x := by
  have p := (Real.cos_pos_of_mem_Ioo hx).ne'
  have h := (((Real.hasDerivAt_sin x).const_mul g).const_sub (betaPeak g)).sub
    (((Real.hasDerivAt_cos x).log p).const_mul 2)
  change HasDerivAt (angularTime g) _ x at h
  convert h using 1
  unfold angularSlope
  rw [Real.tan_eq_sin_div_cos]
  ring

theorem angularSlope_derivative (g : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    HasDerivAt (angularSlope g) (2/(Real.cos x)^2+g*Real.sin x) x := by
  have h := ((Real.hasDerivAt_tan_of_mem_Ioo hx).const_mul (2:ℝ)).sub
    ((Real.hasDerivAt_cos x).const_mul g)
  change HasDerivAt (angularSlope g) _ x at h
  convert h using 1
  ring

theorem angularSlope_strictMono {g : ℝ} (hg : |g| ≤ 1) :
    StrictMonoOn (angularSlope g) (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun x hx => (angularSlope_derivative g hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioo] at hx
  rw [(angularSlope_derivative g hx).deriv]
  have cospos := Real.cos_pos_of_mem_Ioo hx
  have tw : (2:ℝ) ≤ 2/(Real.cos x)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos cospos)).mpr
    nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.sin x)]
  have l : |g*Real.sin x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hg (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  linarith [(abs_le.mp l).1]

theorem stationaryAngle_spec (g : ℝ) :
    stationaryAngle g ∈ Ioo (-(Real.pi/2)) (Real.pi/2) ∧
      angularTime g (stationaryAngle g) = 0 ∧ angularSlope g (stationaryAngle g) = 0 := by
  let z := betaStationary g
  let x := stationaryAngle g
  obtain ⟨p,d,f⟩ := betaStationary_spec g
  have left : -1 < z := by
    by_contra! h
    change 0 < 1-z^2 at p
    nlinarith [mul_nonneg (show 0 ≤ -z by linarith) (show 0 ≤ -1-z by linarith)]
  have right : z < 1 := by
    by_contra! h
    change 0 < 1-z^2 at p
    nlinarith [mul_nonneg (show 0 ≤ z by linarith) (sub_nonneg.mpr h)]
  have h : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    unfold x stationaryAngle
    refine ⟨?_,Real.arcsin_lt_pi_div_two.mpr right⟩
    have m : Real.arcsin (-z) < Real.pi/2 :=
      Real.arcsin_lt_pi_div_two.mpr (by linarith [left])
    rw [Real.arcsin_neg] at m
    simpa only [neg_neg] using neg_lt_neg m
  have c := Real.cos_pos_of_mem_Ioo h
  have s : Real.sin x = z := Real.sin_arcsin left.le right.le
  have sq : (Real.cos x)^2 = 1-z^2 := by nlinarith [Real.sin_sq_add_cos_sq x,s]
  have Q : Real.log (1-z^2) = 2*Real.log (Real.cos x) := by
    rw [← sq,Real.log_pow]
    norm_num
  refine ⟨h,?_,?_⟩
  · unfold angularTime
    rw [f,s,Q]
    ring
  · change 2*Real.tan x-g*Real.cos x = 0
    rw [Real.tan_eq_sin_div_cos,s]
    have e : 2*(z/Real.cos x)-g*Real.cos x = (2*z-g*(Real.cos x)^2)/Real.cos x := by
      field_simp [c.ne']
    rw [e,sq,show 2*z-g*(1-z^2) = 0 from sub_eq_zero.mpr d.symm,zero_div]

theorem angularTime_antiOn_left {g : ℝ} (hg : |g| ≤ 1) :
    StrictAntiOn (angularTime g) (Ioc (-(Real.pi/2)) (stationaryAngle g)) := by
  obtain ⟨S,_,Z⟩ := stationaryAngle_spec g
  apply strictAntiOn_of_deriv_neg (convex_Ioc ..)
  · intro t ht
    exact (angularTime_derivative g ⟨ht.1,ht.2.trans_lt S.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have h : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨ht.1,ht.2.trans S.2⟩
    rw [(angularTime_derivative g h).deriv,← Z]
    exact (angularSlope_strictMono hg) h S ht.2

theorem angularTime_monoOn_right {g : ℝ} (hg : |g| ≤ 1) :
    StrictMonoOn (angularTime g) (Ico (stationaryAngle g) (Real.pi/2)) := by
  obtain ⟨S,_,Z⟩ := stationaryAngle_spec g
  apply strictMonoOn_of_deriv_pos (convex_Ico ..)
  · intro t ht
    exact (angularTime_derivative g ⟨S.1.trans_le ht.1,ht.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    have h : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨S.1.trans ht.1,ht.2⟩
    rw [(angularTime_derivative g h).deriv,← Z]
    exact (angularSlope_strictMono hg) S h ht.1

end GLZ.WaveNodes
