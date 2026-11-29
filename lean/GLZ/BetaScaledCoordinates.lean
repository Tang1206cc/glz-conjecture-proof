module

public import GLZ.BetaScaledTime
public import GLZ.BetaSectorDensity

/-! The scaled saddle coordinate is compatible with the global Beta
inverse. The stationary displacement removes the linear term exactly. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def betaLocalGamma (g : ℝ) : ℝ :=
  (1-betaStationary g)/(1+betaStationary g)

theorem betaStationary_le_five_twelfths {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    0 ≤ betaStationary g ∧ betaStationary g ≤ 5/12 := by
  let z := betaStationary g
  have z₀ : 0 ≤ z := by unfold z betaStationary; positivity [hg.1]
  have nz : 0 < 1-z^2 := (betaStationary_spec g).1
  have e : g*(1-z^2) = 2*z := (betaStationary_spec g).2.1
  have k := mul_le_of_le_one_left nz.le hg.2
  refine ⟨z₀,?_⟩
  by_contra! h
  have z₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ 5/12 by norm_num) h.le 2
  nlinarith only [e,k,z₂,h]

theorem betaLocalGamma_mem {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    betaLocalGamma g ∈ Icc (7/17:ℝ) 1 := by
  obtain ⟨z₀,z₁⟩ := betaStationary_le_five_twelfths hg
  have p : 0 < 1+betaStationary g := by positivity
  unfold betaLocalGamma
  constructor
  · exact (le_div_iff₀ p).mpr (by linarith only [z₁])
  · exact (div_le_iff₀ p).mpr (by linarith only [z₀])

theorem betaLocalGamma_unit {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) : betaLocalGamma g ∈ Icc (0:ℝ) 1 :=
  Icc_subset_Icc_left (by norm_num) (betaLocalGamma_mem hg)

theorem betaLocalGamma_linear {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    g*(1-betaStationary g) = 1-betaLocalGamma g := by
  let z := betaStationary g
  have p : 0 < 1+z := by have p := (betaStationary_le_five_twelfths hg).1; positivity
  have e : g*(1-z^2) = 2*z := (betaStationary_spec g).2.1
  change g*(1-z) = 1-(1-z)/(1+z)
  field_simp [p.ne']
  linear_combination e

theorem betaLocalGamma_leading_lower {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    21/100 < (3/5)^2*betaScaledLeading (betaLocalGamma g) := by
  have h := (betaLocalGamma_mem hg).1
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/17) h 2
  unfold betaScaledLeading
  nlinarith only [h₂]

theorem betaScaledTime_exp_neg {γ : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    Complex.exp (-(betaScaledTime γ u)) =
      Complex.exp (((1-γ:ℝ):ℂ)*u)*(1-u)*(1+(γ:ℂ)*u) := by
  have n : 1-u ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hu
    exact (lt_irrefl 1) hu
  have k : ‖(γ:ℂ)*u‖ < 1 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hγ.2).trans_lt hu
  have m : 1+(γ:ℂ)*u ≠ 0 := by
    intro e
    have e' : (γ:ℂ)*u = -(1:ℂ) := by linear_combination e
    rw [e',norm_neg,norm_one] at k
    exact (lt_irrefl 1) k
  rw [show -(betaScaledTime γ u) = ((1-γ:ℝ):ℂ)*u+Complex.log (1-u)+Complex.log (1+(γ:ℂ)*u) by
    unfold betaScaledTime
    ring,Complex.exp_add,Complex.exp_add,Complex.exp_log n,Complex.exp_log m]

noncomputable def betaScaledPoint (g : ℝ) (u : ℂ) : ℂ :=
  (betaStationary g:ℂ)+((1-betaStationary g:ℝ):ℂ)*u

theorem betaScaledPoint_norm_lt_two {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖betaScaledPoint g u‖ < 2 := by
  let z := betaStationary g
  obtain ⟨z₀,z₁⟩ : 0 ≤ z ∧ z ≤ 5/12 := betaStationary_le_five_twelfths hg
  have zp : 0 < 1-z := by linarith only [z₁]
  unfold betaScaledPoint
  calc
    _ ≤ z+(1-z)*‖u‖ := by
      have e := norm_add_le (z:ℂ) (((1-z:ℝ):ℂ)*u)
      rwa [norm_mul,norm_real,norm_real,Real.norm_of_nonneg z₀,Real.norm_of_nonneg zp.le] at e
    _ ≤ 1 := by
      have e := mul_le_mul_of_nonneg_left hu.le zp.le
      linarith only [e]
    _ < _ := by norm_num

theorem betaScaledPoint_equation {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) :
    betaSectorFun g (betaScaledPoint g u) = betaSectorTarget g (betaScaledTime (betaLocalGamma g) u) := by
  let z := betaStationary g
  let γ := betaLocalGamma g
  let x := betaScaledPoint g u
  let t := betaScaledTime γ u
  have p : 0 < 1+z := by have p := (betaStationary_le_five_twelfths hg).1; positivity
  have G : ((g*(1-z):ℝ):ℂ) = ((1-γ:ℝ):ℂ) := congrArg Complex.ofReal (betaLocalGamma_linear hg)
  have F : (g:ℂ)*x = (g:ℂ)*(z:ℂ)+((1-γ:ℝ):ℂ)*u := by
    rw [← G,ofReal_mul]
    unfold x betaScaledPoint z
    ring
  have E : 1-x^2 = (1-(z:ℂ)^2)*(1-u)*(1+(γ:ℂ)*u) := by
    have h : (γ:ℂ)*((1+z:ℝ):ℂ) = ((1-z:ℝ):ℂ) := by
      rw [← ofReal_mul,show γ*(1+z) = 1-z from div_mul_cancel₀ _ p.ne']
    have h' : (γ:ℂ)*(1+(z:ℂ)) = 1-(z:ℂ) := by simpa only [ofReal_add,ofReal_sub,ofReal_one] using h
    unfold x betaScaledPoint z
    push_cast
    linear_combination -((1-(betaStationary g:ℂ))*(1-u)*u)*h'
  unfold betaSectorFun betaSectorTarget
  change Complex.exp ((g:ℂ)*x)*(1-x^2) = Complex.exp ((betaPeak g:ℂ)-t)
  rw [F,E,Complex.exp_add ((g:ℂ)*(z:ℂ)) _,
    show (betaPeak g:ℂ)-t = (betaPeak g:ℂ)+(-t) by ring,Complex.exp_add (betaPeak g:ℂ) _,
    betaScaledTime_exp_neg (betaLocalGamma_unit hg) hu]
  rw [← ofReal_exp,← betaSectorFun_at_stationary g,betaSectorFun]
  ring

end GLZ.WaveNodes
