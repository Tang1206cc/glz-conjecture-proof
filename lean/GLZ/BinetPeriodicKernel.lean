module

public import GLZ.BinetLaplace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A nonnegative periodic quadratic gives the increments of the Binet
remainder. The rational-kernel form also works in the upper half-plane. -/

@[expose] public section

namespace GLZ.Binet

open Set MeasureTheory

noncomputable def parabolicWeight (x : ℝ) : ℝ := x*(1-x)/2

noncomputable def periodicWeight (x : ℝ) : ℝ := parabolicWeight (Int.fract x)

theorem parabolicWeight_bounds {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ parabolicWeight x ∧ parabolicWeight x ≤ 1/8 ∧ 2*parabolicWeight x ≤ x := by
  unfold parabolicWeight
  refine ⟨div_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) (by norm_num),?_,?_⟩
  · nlinarith only [sq_nonneg (x-1/2)]
  · nlinarith only [sq_nonneg x]

theorem periodicWeight_bounds (x : ℝ) : 0 ≤ periodicWeight x ∧ periodicWeight x ≤ 1/8 := by
  have h := parabolicWeight_bounds (x := Int.fract x) ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩
  exact ⟨h.1,h.2.1⟩

theorem two_mul_periodicWeight_le {x : ℝ} (h : 0 ≤ x) : 2*periodicWeight x ≤ x := by
  have p := (parabolicWeight_bounds ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩).2.2
  have e : Int.fract x ≤ x := by
    unfold Int.fract
    exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr h)
  exact p.trans e

theorem parabolicWeight_laplace {t : ℝ} (ht : 0 < t) :
    t*(∫ x in (0:ℝ)..1, parabolicWeight x*Real.exp (-t*x)) =
      (1-Real.exp (-t))*kernel t/t := by
  let P (x : ℝ) := x^2/(2*t)+(1/t^2-1/(2*t))*x+(1/t^3-1/(2*t^2))
  let F (x : ℝ) := Real.exp (-t*x)*P x
  have D (x : ℝ) : HasDerivAt F (parabolicWeight x*Real.exp (-t*x)) x := by
    have dp : HasDerivAt P (x/t+(1/t^2-1/(2*t))) x := by
      have p := ((((hasDerivAt_id x).pow 2).div_const (2*t)).add
        ((hasDerivAt_id x).const_mul (1/t^2-1/(2*t)))).add_const (1/t^3-1/(2*t^2))
      have e : (2:ℝ)*x^(2-1:ℕ)*1/(2*t)+(1/t^2-1/(2*t))*1 =
          x/t+(1/t^2-1/(2*t)) := by
        norm_num
        field_simp [ht.ne'] <;> ring
      change HasDerivAt P ((2:ℝ)*x^(2-1:ℕ)*1/(2*t)+(1/t^2-1/(2*t))*1) x at p
      exact e ▸ p
    have df := (((hasDerivAt_id x).const_mul (-t)).exp).mul dp
    change HasDerivAt F _ x at df
    convert df using 1
    unfold P parabolicWeight
    simp only [id_eq,mul_one]
    field_simp [ht.ne'] <;> ring
  have i : IntervalIntegrable (fun x : ℝ => parabolicWeight x*Real.exp (-t*x)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold parabolicWeight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x) i,kernel_mul_sub_exp ht]
  unfold F P
  simp only [one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,mul_zero,mul_one,
    Real.exp_zero,one_mul,zero_add,add_zero]
  field_simp [ht.ne'] <;> ring

end GLZ.Binet
