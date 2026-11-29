module

public import GLZ.BarnesBoundary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Conjugating the fast branch and rescaling the slow branch puts
both physical wave integrals on the same imaginary ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable def barnesBackDensity (N : ℕ) (a r t : ℝ) : ℂ :=
  I*(I*(t:ℂ))^N*barnesRawWave a (Real.sqrt (a*r)) (-(I*(t:ℂ)))

noncomputable def barnesSlowScaledDensity (N : ℕ) (a r t : ℝ) : ℂ :=
  I*(I*(t:ℂ))^N*(a:ℂ)*barnesRawWave a⁻¹ (Real.sqrt (a*r)/a) ((a:ℂ)*(I*(t:ℂ)))

private theorem neg_one_pow_sq_complex (n : ℕ) : ((-1:ℂ)^n)^2 = 1 := by
  rw [← pow_mul,mul_comm n 2,pow_mul,neg_sq]
  simp only [one_pow]

private theorem neg_one_pow_sq_real (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
  rw [← pow_mul,mul_comm n 2,pow_mul,neg_sq]
  simp only [one_pow]

theorem barnesBackDensity_eq (N : ℕ) {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    barnesBackDensity N a r t = -(((-1:ℝ)^N:ℝ):ℂ)*conj (barnesImaginaryDensity N a r t) := by
  let s := I*(t:ℂ)
  have si : s.im ≠ 0 := by
    unfold s
    simpa only [mul_im,I_re,I_im,ofReal_im,ofReal_re,zero_mul,one_mul,zero_add] using ht.ne'
  have c : conj s = -s := by unfold s; simp only [map_mul,conj_I,conj_ofReal,neg_mul]
  have E := barnesRawWave_conj (a := a) (Real.sqrt_pos.mpr (mul_pos ha hr)) si
  rw [c] at E
  change I*s^N*barnesRawWave a (Real.sqrt (a*r)) (-s) =
    -(((-1:ℝ)^N:ℝ):ℂ)*conj (I*s^N*barnesRawWave a (Real.sqrt (a*r)) s)
  rw [E,map_mul,map_mul,map_pow,conj_I,c,show -s = (-1:ℂ)*s by ring,mul_pow,ofReal_pow,ofReal_neg,ofReal_one]
  have h := neg_one_pow_sq_complex N
  linear_combination -(I*s^N*conj (barnesRawWave a (Real.sqrt (a*r)) s))*h

theorem barnesSlowScaledDensity_eq (N : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (t : ℝ) :
    barnesSlowScaledDensity N a r t =
      ((a:ℂ)^N)⁻¹*((a:ℂ)*barnesImaginaryDensity N a⁻¹ r (a*t)) := by
  have q : Real.sqrt (a*r)/a = Real.sqrt (a⁻¹*r) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow,Real.sq_sqrt (mul_nonneg ha.le hr.le),Real.sq_sqrt
      (mul_nonneg (inv_nonneg.mpr ha.le) hr.le)]
    field_simp [ha.ne']
  unfold barnesSlowScaledDensity barnesImaginaryDensity
  rw [q,ofReal_mul,show I*((a:ℂ)*(t:ℂ)) = (a:ℂ)*(I*(t:ℂ)) by ring,mul_pow]
  field_simp [ofReal_ne_zero.mpr ha.ne'] <;> ring

theorem barnesSlowScaledDensity_integrable {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) : IntegrableOn (barnesSlowScaledDensity N a r) (Ioi 0) := by
  have e := barnesImaginaryDensity_integrable hN (inv_pos.mpr ha) hr
  have i := (integrableOn_Ioi_comp_mul_left_iff (barnesImaginaryDensity N a⁻¹ r) 0 ha).mpr
    (by simpa only [mul_zero] using e)
  rw [funext (barnesSlowScaledDensity_eq N ha hr)]
  exact (i.const_mul (a:ℂ)).const_mul ((a:ℂ)^N)⁻¹

theorem barnesBackDensity_integrable {N : ℕ} (hN : 0 < N) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) : IntegrableOn (barnesBackDensity N a r) (Ioi 0) := by
  have H := Complex.conjCLE.toContinuousLinearMap.integrable_comp (barnesImaginaryDensity_integrable hN ha hr)
  apply (H.const_mul (-(((-1:ℝ)^N:ℝ):ℂ))).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t (ht : 0 < t)
  exact (barnesBackDensity_eq N ha hr ht).symm

noncomputable def barnesRawPair (N : ℕ) (a r : ℝ) : ℂ :=
  ∫ t in Ioi (0:ℝ), barnesBackDensity N a r t+barnesSlowScaledDensity N a r t

theorem barnesRawPair_eq {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    barnesRawPair N a r =
      -(((-1:ℝ)^N:ℝ):ℂ)*conj (barnesImaginaryIntegral N a r)+
        ((a:ℂ)^N)⁻¹*barnesImaginaryIntegral N a⁻¹ r := by
  have A : (∫ t in Ioi (0:ℝ), barnesBackDensity N a r t) =
      -(((-1:ℝ)^N:ℝ):ℂ)*conj (barnesImaginaryIntegral N a r) := by
    rw [barnesImaginaryIntegral,← integral_conj,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => barnesBackDensity_eq N ha hr ht)
  have B : (∫ t in Ioi (0:ℝ), barnesSlowScaledDensity N a r t) =
      ((a:ℂ)^N)⁻¹*barnesImaginaryIntegral N a⁻¹ r := by
    simp_rw [barnesSlowScaledDensity_eq N ha hr]
    rw [integral_const_mul,integral_const_mul,integral_comp_mul_left_Ioi _ _ ha,mul_zero,Complex.real_smul,
      ofReal_inv,← mul_assoc (a:ℂ),mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'),one_mul,barnesImaginaryIntegral]
  unfold barnesRawPair
  rw [integral_add (barnesBackDensity_integrable hN ha hr) (barnesSlowScaledDensity_integrable hN ha hr),A,B]

theorem pencil_eq_barnes_raw_pair {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    Real.pi*r*(pencil N (a/(a-1)^2)).eval (-r) =
      (1+r)^(2*N+1)*((a/(a-1))^N*(-1:ℝ)^N)*(barnesRawPair N a r).im := by
  let v := a/(a-1)
  let u := -(1/(a-1))
  let ε := (-1:ℝ)^N
  let X := barnesImaginaryIntegral N a r
  let Y := barnesImaginaryIntegral N a⁻¹ r
  have ap := zero_lt_one.trans ha
  have e : u^N = v^N*(ε*(a^N)⁻¹) := by
    have q : u = (-1:ℝ)*v/a := by unfold u v; field_simp [ap.ne',(sub_pos.mpr ha).ne'] <;> ring
    rw [q,div_pow,mul_pow]
    unfold ε
    ring
  have P := pencil_eq_barnes_imaginary hN ha hr
  change _ = (1+r)^(2*N+1)*(((v:ℂ)^N*X+(u:ℂ)^N*Y).im) at P
  have R : (barnesRawPair N a r).im = ε*X.im+(a^N)⁻¹*Y.im := by
    rw [barnesRawPair_eq hN ap hr]
    simp only [← ofReal_pow,← ofReal_inv,← ofReal_neg,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,
      add_zero,conj_im,ε,X,Y]
    ring
  rw [P,R,← ofReal_pow,← ofReal_pow]
  simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,e]
  change _ = (1+r)^(2*N+1)*(v^N*ε)*_
  have h : ε^2 = 1 := neg_one_pow_sq_real N
  linear_combination -((1+r)^(2*N+1)*v^N*X.im)*h

end GLZ.WaveNodes
