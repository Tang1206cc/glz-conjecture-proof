module

public import GLZ.AiryGaussianError
import Mathlib.Analysis.Real.Pi.Bounds

/-! Rational bounds for the two finite sums of Gaussian moments.
Only square-root bounds and the half-integer Gamma recurrence enter
the certificate. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Finset

def halfGammaBound (k : ℕ) : ℚ :=
  [9/5,1,9/10,1,27/20,2,27/8,6].getD k 0

theorem halfGamma_le_bound {k : ℕ} (hk : k < 8) :
    Real.Gamma (((k:ℝ)+1)/2) ≤ (halfGammaBound k:ℝ) := by
  have s : Real.sqrt Real.pi ≤ 9/5 := (Real.sqrt_le_left (by norm_num)).mpr (by
    linarith only [Real.pi_lt_d2])
  have g₁ : Real.Gamma (1/2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have g₃ : Real.Gamma (3/2) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),g₁]
  have g₅ : Real.Gamma (5/2) = (3/4)*Real.sqrt Real.pi := by
    rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.Gamma_add_one (by norm_num),g₃]
    ring
  have g₇ : Real.Gamma (7/2) = (15/8)*Real.sqrt Real.pi := by
    rw [show (7/2:ℝ) = 5/2+1 by norm_num,Real.Gamma_add_one (by norm_num),g₅]
    ring
  have g₂ : Real.Gamma 2 = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have g₄ : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = (2:ℝ)+1 by norm_num,Real.Gamma_add_one (by norm_num),g₂]
    norm_num
  have g₆ : Real.Gamma 4 = 6 := by
    rw [show (4:ℝ) = (3:ℝ)+1 by norm_num,Real.Gamma_add_one (by norm_num),g₄]
    norm_num
  have Q (j : Fin 8) : Real.Gamma (((j.val:ℝ)+1)/2) ≤ (halfGammaBound j.val:ℝ) := by
    fin_cases j <;> norm_num [halfGammaBound,Real.Gamma_one,g₁,g₂,g₃,g₄,g₅,g₆,g₇] <;> linarith only [s]
  exact Q ⟨k,hk⟩

def halfPowerBound (n : ℤ) : ℚ :=
  if 0 ≤ n then (83/50)^n.toNat else (50/67)^n.natAbs

theorem halfPower_le_bound {B : ℝ} (hB : B ∈ Icc (9/5:ℝ) (137/50)) (n : ℤ) :
    B^((n:ℝ)/2) ≤ (halfPowerBound n:ℝ) := by
  have bp : 0 < B := (by norm_num : (0:ℝ) < 9/5).trans_le hB.1
  have sp : 0 < Real.sqrt B := Real.sqrt_pos.mpr bp
  have S₁ : (67/50:ℝ) ≤ Real.sqrt B := (Real.le_sqrt (by norm_num) bp.le).mpr (by
    linarith only [hB.1])
  have S₂ : Real.sqrt B ≤ 83/50 := (Real.sqrt_le_left (by norm_num)).mpr (by
    linarith only [hB.2])
  have E : B^((n:ℝ)/2) = (Real.sqrt B)^n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_intCast,← Real.rpow_mul bp.le]
    congr 1
    ring
  rw [E,halfPowerBound]
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast,Int.natCast_nonneg,ite_true,Int.toNat_natCast,zpow_natCast,
      Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using pow_le_pow_left₀ sp.le S₂ k
  | negSucc k =>
    have a : (Real.sqrt B)⁻¹ ≤ (50/67:ℝ) := by
      rw [show (50/67:ℝ) = (67/50:ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ sp (by norm_num)).mpr S₁
    have hneg : ¬0 ≤ Int.negSucc k := by omega
    simpa only [hneg,ite_false,Int.natAbs_negSucc,zpow_negSucc,
      inv_pow,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using
      pow_le_pow_left₀ (inv_nonneg.mpr sp.le) a (k+1)

noncomputable def unitGaussianCoefficient (d k : ℕ) (B : ℝ) : ℝ :=
  (d.choose k:ℝ)*(Real.sqrt 2)^k*B^((d:ℝ)-(3*(k:ℝ)+1)/2)*
    (Real.Gamma (((k:ℝ)+1)/2)/2)

def unitGaussianBound (d k : ℕ) : ℚ :=
  (d.choose k:ℚ)*(283/200)^k*halfPowerBound (2*(d:ℤ)-3*(k:ℤ)-1)*(halfGammaBound k/2)

theorem unitGaussianCoefficient_le_bound {B : ℝ} (hB : B ∈ Icc (9/5:ℝ) (137/50)) (d : ℕ)
    {k : ℕ} (hk : k < 8) :
    unitGaussianCoefficient d k B ≤ (unitGaussianBound d k:ℝ) := by
  have b₀ : 0 < B := (by norm_num : (0:ℝ) < 9/5).trans_le hB.1
  have p := halfPower_le_bound hB (2*(d:ℤ)-3*(k:ℤ)-1)
  push_cast at p
  rw [show ((2:ℝ)*d-3*k-1)/2 = (d:ℝ)-(3*k+1)/2 by ring] at p
  have s : Real.sqrt 2 ≤ 283/200 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg 2) s k)
    (Nat.cast_nonneg (α := ℝ) (d.choose k))
  have q := mul_le_mul h p (Real.rpow_nonneg b₀.le _) (by positivity)
  have e := div_le_div_of_nonneg_right (halfGamma_le_bound hk) (by norm_num : (0:ℝ) ≤ 2)
  have np : 0 ≤ (halfPowerBound (2*(d:ℤ)-3*(k:ℤ)-1):ℝ) := (Real.rpow_nonneg b₀.le _).trans p
  unfold unitGaussianCoefficient unitGaussianBound
  push_cast
  apply mul_le_mul q e
  · exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by norm_num)
  · positivity

private theorem sum_unitGaussian_le {B : ℝ} (hB : B ∈ Icc (9/5:ℝ) (137/50))
    {d : ℕ} (hd : d < 8) {q : ℚ} (h : (∑ k ∈ range (d+1), unitGaussianBound d k) ≤ q) :
    (∑ k ∈ range (d+1), unitGaussianCoefficient d k B) ≤ (q:ℝ) := by
  have a : (∑ k ∈ range (d+1), unitGaussianCoefficient d k B) ≤
      ∑ k ∈ range (d+1), (unitGaussianBound d k:ℝ) := by
    apply sum_le_sum
    intro k hk
    exact unitGaussianCoefficient_le_bound hB d (by have e := mem_range.mp hk; omega)
  rw [← Rat.cast_sum] at a
  exact a.trans (Rat.cast_le.mpr h)

theorem sum_unitGaussian_five_le {B : ℝ} (hB : B ∈ Icc (9/5:ℝ) (137/50)) :
    (∑ k ∈ range 6, unitGaussianCoefficient 5 k B) ≤ 225 :=
  sum_unitGaussian_le hB (by decide : 5 < 8) (q := 225) (by decide +kernel)

theorem sum_unitGaussian_seven_le {B : ℝ} (hB : B ∈ Icc (9/5:ℝ) (137/50)) :
    (∑ k ∈ range 8, unitGaussianCoefficient 7 k B) ≤ 2750 :=
  sum_unitGaussian_le hB (by decide : 7 < 8) (q := 2750) (by decide +kernel)

end GLZ.PositivePhase
