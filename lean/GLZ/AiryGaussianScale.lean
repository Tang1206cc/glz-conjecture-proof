module

public import GLZ.AiryGaussianConstants

/-! Radial Gamma scaling puts every Gaussian term into a single
fractional power of the mean-normalized variable. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Finset

private theorem scaled_gaussian_term {B u γ : ℝ} (hB : 0 < B) (hu : 0 < u) (hg : 0 < γ)
    {d k : ℕ} (hd : 3 ≤ d) (hk : k ≤ d) :
    let t := u/γ^3
    let β := γ*B
    let p := ((k:ℝ)+1)/2
    let q := (6/5:ℝ)*β*t
    (t/γ)*((d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k*(q^(-p)*(Real.Gamma p/2))) =
      γ^(d-3)*(6/5:ℝ)^(-p)*unitGaussianCoefficient d k B*u^(1-p) := by
  let t := u/γ^3
  let β := γ*B
  let p := ((k:ℝ)+1)/2
  let q := (6/5:ℝ)*β*t
  have gN := hg.ne'
  have P : (γ^2)^(-p) = (γ^(k+1))⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hg.le,show ((2:ℕ):ℝ)*(-p) = -(((k+1:ℕ):ℝ)) by
      unfold p; push_cast; ring,Real.rpow_neg hg.le,Real.rpow_natCast]
  have Q : q^(-p) = (6/5:ℝ)^(-p)*B^(-p)*u^(-p)*γ^(k+1) := by
    have e : q = ((6/5:ℝ)*B*u)/γ^2 := by unfold q β t; field_simp [gN] <;> ring
    rw [e,Real.div_rpow (by positivity) (sq_nonneg γ),P,div_inv_eq_mul,
      Real.mul_rpow (by positivity) hu.le,Real.mul_rpow (by norm_num) hB.le]
  have PN : γ^(d-k)*γ^(k+1) = γ^(d-3)*γ^4 := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have U : u*u^(-p) = u^(1-p) := by
    calc
      _ = u^(1:ℝ)*u^(-p) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hu,sub_eq_add_neg]
  have TB : B^(d-k)*B^(-p) = B^((d:ℝ)-(3*(k:ℝ)+1)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hB]
    congr 1
    unfold p
    rw [Nat.cast_sub hk]
    ring
  change (t/γ)*((d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k*(q^(-p)*(Real.Gamma p/2))) =
    γ^(d-3)*(6/5:ℝ)^(-p)*unitGaussianCoefficient d k B*u^(1-p)
  rw [Q,← U,unitGaussianCoefficient,← TB]
  have e : (Real.Gamma (((k:ℝ)+1)/2)) = Real.Gamma p := rfl
  rw [e]
  unfold β t
  rw [mul_pow]
  calc
    _ = (γ^(d-k)*γ^(k+1))/(γ^3*γ)*
        ((6/5:ℝ)^(-p)*((d.choose k:ℝ)*(Real.sqrt 2)^k*(B^(d-k)*B^(-p))*
          (Real.Gamma p/2))*(u*u^(-p))) := by ring
    _ = _ := by
      rw [PN,show γ^3*γ = γ^4 by ring,mul_div_cancel_right₀ _ (pow_ne_zero 4 gN)]
      ring

theorem scaled_gaussianPolynomial_le {B u γ : ℝ} (hB : 0 < B) (hu : 0 < u) (hg : 0 < γ)
    {d : ℕ} (hd : 3 ≤ d) :
    let t := u/γ^3
    let β := γ*B
    let q := (6/5:ℝ)*β*t
    (t/γ)*gaussianPolynomialMoment d β q ≤ γ^(d-3)*
      ∑ k ∈ range (d+1), unitGaussianCoefficient d k B*u^((1-(k:ℝ))/2) := by
  let t := u/γ^3
  let β := γ*B
  let q := (6/5:ℝ)*β*t
  change (t/γ)*gaussianPolynomialMoment d β q ≤ _
  unfold gaussianPolynomialMoment
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  let p := ((k:ℝ)+1)/2
  have K : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have A : (t/γ)*((d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k*(q^(-p)*(Real.Gamma p/2))) =
      γ^(d-3)*(6/5:ℝ)^(-p)*unitGaussianCoefficient d k B*u^(1-p) :=
    scaled_gaussian_term hB hu hg hd K
  change (t/γ)*((d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k*(q^(-p)*(Real.Gamma p/2))) ≤ _
  have L : (6/5:ℝ)^(-p) ≤ 1 := by
    have pp : 0 ≤ p := by unfold p; positivity
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos zero_lt_one (by norm_num : (1:ℝ) ≤ 6/5) (neg_nonpos.mpr pp)
  have F : 0 ≤ unitGaussianCoefficient d k B := by unfold unitGaussianCoefficient; positivity
  rw [A,show 1-p = (1-(k:ℝ))/2 by unfold p; ring]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hg.le _) L) F)
    (Real.rpow_nonneg hu.le _)).trans_eq (by ring)

end GLZ.PositivePhase
