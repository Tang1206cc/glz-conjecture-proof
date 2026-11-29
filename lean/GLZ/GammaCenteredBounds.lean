module

public import GLZ.GammaCenteredMoments

/-! Uniform bounds for the centered Gamma moments used at the turning
point. The Cauchy estimates can be obtained by a quadratic majorant
for the absolute value. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

theorem unit_centered_two_integrable {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    IntegrableOn (fun t => density m t*(t/m)^p*(t/m-1)^2) (Ioi 0) := by
  let f (q t : ℝ) := density m t*(t/m)^q
  have h₁ : 0 < m+(p+1) := by linarith
  have h₂ : 0 < m+(p+1+1) := by linarith
  have i₀ : IntegrableOn (f p) (Ioi 0) := unit_power_integrable hm hp
  have i₁ : IntegrableOn (f (p+1)) (Ioi 0) := unit_power_integrable hm h₁
  have i₂ : IntegrableOn (f (p+1+1)) (Ioi 0) := unit_power_integrable hm h₂
  apply ((i₂.sub (i₁.const_mul 2)).add i₀).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)] with t ht
  change f (p+1+1) t-2*f (p+1) t+f p t = _
  unfold f
  rw [Real.rpow_add_one (div_pos ht hm).ne',Real.rpow_add_one (div_pos ht hm).ne']
  ring

theorem integral_unit_centered_one {m : ℝ} (hm : 0 < m) :
    let f := fun t => density m t*(t/m-1)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t) = 0 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f (t : ℝ) := density m t*(t/m-1)
  let a (t : ℝ) := density m t*(t/m)^(1:ℝ)
  let b (t : ℝ) := density m t*(t/m)^(0:ℝ)
  have iA : Integrable a μ := unit_power_integrable hm (by linarith : 0 < m+1)
  have iB : Integrable b μ := unit_power_integrable hm (by simpa only [add_zero] using hm)
  have e : f = fun t => a t-b t := by
    funext t
    simp only [f,a,b,Real.rpow_one,Real.rpow_zero,mul_one]
    ring
  change Integrable f μ ∧ (∫ t, f t ∂μ) = 0
  rw [e,integral_sub iA iB]
  refine ⟨iA.sub iB,?_⟩
  unfold a b μ
  rw [integral_unit_power hm (by linarith : 0 < m+1),
    integral_unit_power hm (by linarith : 0 < m+0),unitMoment_one hm,unitMoment_zero hm,sub_self]

theorem integral_unit_variance {m : ℝ} (hm : 0 < m) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m-1)^2) = 1/m := by
  have q := integral_unit_centered_two (p := 0) hm (by simpa only [add_zero] using hm)
  simp only [Real.rpow_zero,mul_one,unitMoment_zero hm,zero_mul,add_zero,one_mul] at q
  rw [q]
  field_simp [hm.ne']

theorem integral_unit_centered_two_le {m p : ℝ} (hm : 401 ≤ m) (hp : p ∈ Icc (-3:ℝ) 2) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m)^p*(t/m-1)^2) ≤ (21/20)/m := by
  have mp : 0 < m := by linarith
  have qp : 0 < m+p := by linarith only [hm,hp.1]
  rw [integral_unit_centered_two mp qp]
  have P : p*(p+1) ≤ 6 := by
    nlinarith only [mul_nonneg (show 0 ≤ p+3 by linarith only [hp.1]) (sub_nonneg.mpr hp.2)]
  have V : 0 ≤ m+p*(p+1) := by
    nlinarith only [hm,sq_nonneg (p+1/2)]
  have A := mul_le_mul_of_nonneg_right (unitMoment_le_103_extended hm hp) V
  have B : (103/100:ℝ)*(m+p*(p+1)) ≤ (21/20)*m := by
    linarith only [hm,P]
  rw [show (21/20:ℝ)/m = ((21/20)*m)/m^2 by field_simp [mp.ne']]
  exact div_le_div_of_nonneg_right (A.trans B) (sq_nonneg _)

theorem integral_unit_centered_four_zero_le {m : ℝ} (hm : 401 ≤ m) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m-1)^4) ≤ (31/10)/m^2 := by
  have mp : 0 < m := by linarith
  have eq := (unit_centered_four (p := 0) mp (by simpa only [add_zero] using mp)).2
  simp only [Real.rpow_zero,mul_one,unitMoment_zero mp,zero_mul,mul_zero,add_zero,zero_add,one_mul] at eq
  rw [eq,show (31/10:ℝ)/m^2 = ((31/10)*m^2)/m^4 by field_simp [mp.ne']]
  apply div_le_div_of_nonneg_right _ (pow_nonneg mp.le _)
  nlinarith only [mul_nonneg (show 0 ≤ m-401 by linarith) mp.le,hm]

theorem integral_unit_centered_four_neg_one_le {m : ℝ} (hm : 401 ≤ m) :
    (∫ t in Ioi (0:ℝ), density m t*(t/m)^(-1:ℝ)*(t/m-1)^4) ≤ (31/10)/m^2 := by
  have mp : 0 < m := by linarith
  have eq := (unit_centered_four (p := -1) mp (by linarith)).2
  rw [eq,show (31/10:ℝ)/m^2 = ((31/10)*m^2)/m^4 by field_simp [mp.ne']]
  apply div_le_div_of_nonneg_right _ (pow_nonneg mp.le _)
  have G := unitMoment_le_103_extended hm (show (-1:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num)
  have P : 0 ≤ 3*m^2-2*m := by nlinarith only [mul_nonneg (show 0 ≤ m-401 by linarith) mp.le,hm]
  norm_num
  calc
    unitMoment m (-1)*(3*m^2 + -(2*m)) ≤ (103/100)*(3*m^2-2*m) := by
      simpa only [sub_eq_add_neg] using mul_le_mul_of_nonneg_right G P
    _ ≤ _ := by nlinarith only [sq_nonneg m,mp.le]

theorem abs_le_quadratic {x k : ℝ} (hk : 0 < k) : |x| ≤ (k*x^2+1/k)/2 := by
  have h := sq_nonneg (k*|x|-1)
  rw [show ((k*|x|-1)^2) = k^2*x^2-2*k*|x|+1 by rw [← sq_abs x]; ring] at h
  have e : (k*x^2+1/k)/2 = (k*x^2*k+1)/(2*k) := by field_simp
  rw [e]
  apply (le_div_iff₀ (by positivity : 0 < 2*k)).mpr
  nlinarith only [h]

end GLZ.GammaExpectation
