module

public import GLZ.AiryTaylor
public import GLZ.GammaUnitPowers

/-! The weighted Airy remainder retains the first-order term whose
Gamma mean is exactly zero. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set GLZ.AirySeries

private theorem weighted_curvature_factor {u p : ℝ} (hu : 0 < u)
    (hp : p ≤ max (u^(-1/3:ℝ)) (u^(1/6:ℝ))) :
    p*max 1 (u^(2/3:ℝ))*(max 1 (u^(-1/3:ℝ)))^2 ≤ max (u^(-1:ℝ)) (u^(5/6:ℝ)) := by
  let a := u^(-1/3:ℝ)
  let b := u^(1/6:ℝ)
  let c := u^(2/3:ℝ)
  change p*max 1 c*(max 1 a)^2 ≤ _
  rcases le_total 1 u with B | B
  · have a₁ : a ≤ 1 := by
      unfold a
      have h := Real.rpow_le_rpow_of_nonpos zero_lt_one B (by norm_num : (-1/3:ℝ) ≤ 0)
      rwa [Real.one_rpow] at h
    have b₁ : 1 ≤ b := Real.one_le_rpow B (by norm_num)
    have c₁ : 1 ≤ c := Real.one_le_rpow B (by norm_num)
    have e : b*c = u^(5/6:ℝ) := by unfold b c; rw [← Real.rpow_add hu]; congr 1; ring
    rw [max_eq_right c₁,max_eq_left a₁,one_pow,mul_one]
    exact ((mul_le_mul_of_nonneg_right (hp.trans (max_le (a₁.trans b₁) le_rfl))
      (Real.rpow_nonneg hu.le _)).trans_eq e).trans (le_max_right _ _)
  · have a₁ : 1 ≤ a := by
      unfold a
      have h := Real.rpow_le_rpow_of_nonpos hu B (by norm_num : (-1/3:ℝ) ≤ 0)
      rwa [Real.one_rpow] at h
    have b₁ : b ≤ 1 := Real.rpow_le_one hu.le B (by norm_num)
    have c₁ : c ≤ 1 := Real.rpow_le_one hu.le B (by norm_num)
    have e : a*a^2 = u^(-1:ℝ) := by
      rw [← pow_succ',show 2+1 = (3:ℕ) by norm_num]
      unfold a
      rw [← Real.rpow_mul_natCast hu.le]
      congr 1
      norm_num
    rw [max_eq_left c₁,max_eq_right a₁,mul_one]
    exact ((mul_le_mul_of_nonneg_right (hp.trans (max_le le_rfl (b₁.trans a₁)))
      (sq_nonneg a)).trans_eq e).trans (le_max_left _ _)

theorem abs_weighted_airyTaylor_le {x u p : ℝ} (hx : 0 ≤ x) (hu : 0 < u)
    (hp : p ∈ Icc (min (u^(-1/3:ℝ)) (u^(1/6:ℝ))) (max (u^(-1/3:ℝ)) (u^(1/6:ℝ)))) :
    |p*airyValue (x*u^(2/3:ℝ))-p*airyValue x-(2/3)*x*deriv airyValue x*(u-1)| ≤
      (2/15)*x^3*max (u^(-1:ℝ)) (u^(5/6:ℝ))*(u-1)^2+
        |x*deriv airyValue x| * ((2+p)/9)*(1+u^(-4/3:ℝ))*(u-1)^2 := by
  let v := u^(2/3:ℝ)
  let d := u-1
  let η := airyValue (x*v)-airyValue x-deriv airyValue x*(x*v-x)
  let L := (p-1)*((2/3)*d)+p*(v-1-(2/3)*d)
  let D := x*deriv airyValue x
  let A := max 1 (u^(-1/3:ℝ))
  let B := max (u^(-1:ℝ)) (u^(5/6:ℝ))
  let C := 1+u^(-4/3:ℝ)
  have v₀ : 0 ≤ v := Real.rpow_nonneg hu.le _
  have p₀ : 0 ≤ p := (le_min (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg hu.le _)).trans hp.1
  have C₀ : 0 ≤ C := by unfold C; positivity
  have a₀ : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have M : max x (x*v) = x*max 1 v := by
    rcases le_total 1 v with h | h
    · have q := le_mul_of_one_le_right hx h
      rw [max_eq_right h,max_eq_right q]
    · have q := mul_le_of_le_one_right hx h
      rw [max_eq_left h,max_eq_left q,mul_one]
  have Hη : |η| ≤ (3/10)*x^3*max 1 v*(v-1)^2 := by
    apply (airyValue_taylor_error hx (mul_nonneg hx v₀)).trans_eq
    rw [M]
    ring
  have Hδ : (v-1)^2 ≤ ((2/3)*A)^2*d^2 := by
    have h := abs_unitTwoThirds_sub_one_le hu
    have E := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [sq_abs,mul_pow,A,d] using E
  have F : p*max 1 v*A^2 ≤ B := weighted_curvature_factor hu hp.2
  have T : p * |η| ≤ (2/15)*x^3*B*d^2 := calc
    _ ≤ p*((3/10)*x^3*max 1 v*(v-1)^2) := mul_le_mul_of_nonneg_left Hη p₀
    _ ≤ p*((3/10)*x^3*max 1 v*(((2/3)*A)^2*d^2)) := by
      apply mul_le_mul_of_nonneg_left _ p₀
      apply mul_le_mul_of_nonneg_left Hδ
      exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
    _ = ((2/15)*x^3*d^2)*(p*max 1 v*A^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left F (by positivity)).trans_eq (by ring)
  have hL : |L| ≤ ((2+p)/9)*C*d^2 := by
    unfold L
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg p₀,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
    have h₁ : |p-1| * ((2/3)*|d|) ≤ (2/9)*C*d^2 := by
      have E := mul_le_mul_of_nonneg_right (unitAmplitude_abs_sub_one_le hu hp)
        (show 0 ≤ (2/3)*|d| by positivity)
      apply E.trans_eq
      change (1/3:ℝ)*C*|d| * ((2/3)*|d|) = _
      rw [← sq_abs d]
      ring
    have h₂ : p * |v-1-(2/3)*d| ≤ p*((1/9)*C*d^2) :=
      mul_le_mul_of_nonneg_left (unitTwoThirds_taylor_le hu) p₀
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have E : p*airyValue (x*v)-p*airyValue x-(2/3)*x*deriv airyValue x*d = p*η+D*L := by
    unfold η D L
    ring
  change |p*airyValue (x*v)-p*airyValue x-(2/3)*x*deriv airyValue x*d| ≤ _
  rw [E]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg p₀]
  exact (add_le_add T (mul_le_mul_of_nonneg_left hL (abs_nonneg D))).trans_eq
    (by change _ = (2/15)*x^3*B*d^2+|D| * ((2+p)/9)*C*d^2; ring)

end GLZ.PositivePhase
