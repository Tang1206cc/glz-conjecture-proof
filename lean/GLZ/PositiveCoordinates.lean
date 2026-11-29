module

public import GLZ.ReflectionPhase

/-! The spectral parameters in the reflected Gamma integral agree
with the test locations on the original real polynomial axis. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set

theorem sigma_eq_spectralContrast {a : ℝ} (ha : 1 < a) :
    sigma (a/(a-1)^2) = spectralContrast (a-1) (1-a⁻¹) := by
  have ap : 0 < a := by linarith
  have u : 0 < a-1 := by linarith
  have v : 0 < a+1 := by linarith
  have w : 0 < 1-a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have e : 1+4*(a/(a-1)^2) = ((a+1)/(a-1))^2 := by
    field_simp [u.ne']
    ring
  unfold sigma spectralContrast
  rw [e,Real.sqrt_sq (div_nonneg v.le u.le),inv_div]
  have D : a-1+(1-a⁻¹) ≠ 0 := (add_pos u w).ne'
  field_simp [D,ap.ne',v.ne']

theorem spectral_parameter_exists {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 1 < a ∧ c = a/(a-1)^2 := by
  let s := sigma c
  let a := (1+s)/(1-s)
  have S : s ∈ Ioo (0:ℝ) 1 := sigma_mem hc
  have p : 0 < 1-s := sub_pos.mpr S.2
  have ap : 1 < a := (lt_div_iff₀ p).mpr (by linarith [S.1])
  have C : s^2*(1+4*c) = 1 := by
    have P : 0 < 1+4*c := by positivity
    dsimp only [s,sigma]
    rw [inv_pow,Real.sq_sqrt P.le,inv_mul_cancel₀ P.ne']
  have E : a-1 = 2*s/(1-s) := by
    dsimp [a]
    field_simp [p.ne']
    ring
  refine ⟨a,ap,?_⟩
  rw [E]
  dsimp only [a]
  field_simp [p.ne',S.1.ne']
  nlinarith only [C]

theorem reflection_parameters_ordered {a : ℝ} (ha : 1 < a) :
    0 < 1-a⁻¹ ∧ 1-a⁻¹ < a-1 := by
  refine ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ ha),?_⟩
  have ap : 0 < a := by linarith
  have e : (a-1)-(1-a⁻¹) = (a-1)^2/a := by
    field_simp [ap.ne']
  have p : 0 < (a-1)-(1-a⁻¹) := by
    rw [e]
    exact div_pos (pow_pos (sub_pos.mpr ha) 2) ap
  linarith

noncomputable def exteriorScale (A B ν : ℝ) : ℝ := 2*ν/(A+B)

theorem reflectionNu_exteriorScale {A B : ℝ} (h : A+B ≠ 0) (ν : ℝ) :
    reflectionNu A B (exteriorScale A B ν) = ν := by
  unfold reflectionNu exteriorScale
  field_simp

theorem physical_eq_exterior {a β : ℝ} (ha : 1 < a)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    let c := a/(a-1)^2
    let b := exteriorScale (a-1) (1-a⁻¹) (Real.cos β)
    0 < b ∧ physical c β = c/b^2 := by
  let A := a-1
  let B := 1-a⁻¹
  let v := Real.cos β
  let b := exteriorScale A B v
  let c := a/(a-1)^2
  have E := reflection_parameters_ordered ha
  have p : 0 < A+B := add_pos (E.1.trans E.2) E.1
  have vp : 0 < v := Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1,Real.pi_pos],hβ.2⟩
  have bp : 0 < b := div_pos (mul_pos (by norm_num) vp) p
  have eq := reflectionNu_sq ha bp
  change reflectionNu A B b ^ 2 = turn c/(c/b^2) at eq
  rw [show reflectionNu A B b = v from reflectionNu_exteriorScale p.ne' v] at eq
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨bp,?_⟩
  change turn c/v^2 = c/b^2
  apply (div_eq_iff (pow_ne_zero 2 vp.ne')).mpr
  rw [mul_comm]
  exact ((eq_div_iff (div_ne_zero cp.ne' (pow_ne_zero 2 bp.ne'))).mp eq).symm

end GLZ.PositivePhase
