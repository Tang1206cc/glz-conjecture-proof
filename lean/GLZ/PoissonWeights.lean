module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The relative power weights of the odd Fourier modes in the near-origin
window. The bound uses a geometric first weight and a telescoping majorant
for the remaining modes. -/

@[expose] public section

namespace GLZ.PoissonWeights

open Real Finset Filter
open scoped Topology

/-- The absolute power weight of odd mode 2k+3, relative to mode 1. -/
noncomputable def weight (N : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  ((H^2+Real.pi^2)/(H^2+Real.pi^2*(2*(k:ℝ)+3)^2)) ^ (((N:ℝ)+1/2)/2)

private theorem weight_zero (N : ℕ) (H : ℝ) :
    weight N H 0 = ((H^2+Real.pi^2)/(H^2+9*Real.pi^2))^(((N:ℝ)+1/2)/2) := by
  simp only [weight, Nat.cast_zero, mul_zero, zero_add,
    show (3:ℝ)^2 = 9 by norm_num, mul_comm (Real.pi^2) 9]

private theorem exp_neg_seven : exp (-7) ≤ (1/1000:ℝ) := by
  have el : (27/10:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have high : 1000 < exp 7 := calc
    _ < (27/10:ℝ)^7 := by norm_num
    _ ≤ (exp 1)^7 := pow_le_pow_left₀ (by norm_num) el _
    _ = _ := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, inv_eq_one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)

private theorem base_bound {N : ℕ} (hN : 400 ≤ N) {H : ℝ} (hH : H^2 ≤ (81/16)*(N:ℝ))
    (hp9 : 9.8 ≤ Real.pi^2) (hp10 : Real.pi^2 ≤ 10) :
    weight N H 0 ≤ 1/1000 := by
  let A := H^2+Real.pi^2
  let B := H^2+9*Real.pi^2
  let p := ((N:ℝ)+1/2)/2
  have hN' : (400:ℝ) ≤ N := by exact_mod_cast hN
  have bp : 0 < B := by dsimp [B]; positivity
  have r : 0 < A/B := div_pos (by dsimp [A]; positivity) bp
  have logBound := log_le_sub_one_of_pos r
  have hb : B ≤ (53/10)*(N:ℝ) := by dsimp [B]; linarith
  have h7 : 7*B ≤ p*(8*Real.pi^2) := by
    have pn : (N:ℝ)/2 ≤ p := by dsimp [p]; linarith
    nlinarith [mul_le_mul pn hp9 (by norm_num : 0 ≤ (9.8:ℝ)) (by dsimp [p]; positivity)]
  have e : A/B-1 = -(8*Real.pi^2)/B := by
    dsimp [A, B] at *
    field_simp
    ring
  rw [e] at logBound
  have l : p*log (A/B) ≤ -7 := by
    apply (mul_le_mul_of_nonneg_left logBound (by dsimp [p]; positivity)).trans
    rw [← mul_div_assoc, div_le_iff₀ bp]
    nlinarith only [h7]
  have eq : weight N H 0 = (A/B)^p := weight_zero N H
  rw [eq, rpow_def_of_pos r]
  exact (exp_le_exp.mpr (by linarith only [l])).trans exp_neg_seven

private theorem mode_bound {N : ℕ} (hN : 400 ≤ N) {H : ℝ} (hH : H^2 ≤ (81/16)*(N:ℝ))
    (k : ℕ) :
    weight N H k ≤ (1/1000)/(1+3*(k:ℝ)^2) := by
  let A := H^2+Real.pi^2
  let B := H^2+9*Real.pi^2
  let p := ((N:ℝ)+1/2)/2
  let t := Real.pi^2*(4*(k:ℝ)^2+12*k)/B
  have N400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have hp9 : (9.8:ℝ) ≤ Real.pi^2 := by nlinarith [pi_gt_d2, sq_nonneg (Real.pi-3.14)]
  have hp10 : Real.pi^2 ≤ 10 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_lt_d2.le) (show 0 ≤ 3.15+Real.pi by positivity)]
  have bp : 0 < B := by dsimp [B]; positivity
  have tp : 0 ≤ t := by dsimp [t]; positivity
  have bsmall : B ≤ (53/10)*(N:ℝ) := by dsimp [B]; linarith
  have floorLower : (49/100)*(N:ℝ) ≤ ((N/2:ℕ):ℝ) := by
    have h : (N:ℝ)-1 ≤ 2*((N/2:ℕ):ℝ) := by
      have hnat : N ≤ 2*(N/2)+1 := by omega
      have hreal : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
      linarith only [hreal]
    linarith
  have floorUpper : ((N/2:ℕ):ℝ) ≤ p := by
    have h : (2:ℝ)*((N/2:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    dsimp [p]; linarith
  have coeff : 3*B ≤ ((N/2:ℕ):ℝ)*4*Real.pi^2 := by
    nlinarith [mul_le_mul floorLower hp9 (by norm_num : 0 ≤ (9.8:ℝ))
      (Nat.cast_nonneg (N/2) : 0 ≤ ((N/2:ℕ):ℝ))]
  have squeezed : 3*(k:ℝ)^2 ≤ ((N/2:ℕ):ℝ)*t := by
    unfold t
    rw [← mul_div_assoc, le_div_iff₀ bp]
    have v := mul_le_mul_of_nonneg_right coeff (sq_nonneg (k:ℝ))
    nlinarith [show 0 ≤ ((N/2:ℕ):ℝ)*Real.pi^2*(12*(k:ℝ)) by positivity]
  have one : 1 ≤ 1+t := by linarith
  have power : 1+3*(k:ℝ)^2 ≤ (1+t)^p := by
    calc
      _ ≤ 1+((N/2:ℕ):ℝ)*t := by linarith
      _ ≤ (1+t)^(N/2) := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact rpow_le_rpow_of_exponent_le one floorUpper
  have e : weight N H k = weight N H 0 * ((1+t)^p)⁻¹ := by
    have eq : A/(H^2+Real.pi^2*(2*(k:ℝ)+3)^2) = (A/B)*(1+t)⁻¹ := by
      have B0 : B*(1+t) = H^2+Real.pi^2*(2*(k:ℝ)+3)^2 := by
        dsimp only [t]
        field_simp [bp.ne']
        dsimp [B]
        ring
      rw [← B0, div_mul_eq_div_div, div_eq_mul_inv (A/B)]
    have wz : weight N H 0 = (A/B)^p := weight_zero N H
    rw [weight, ← show p = ((N:ℝ)+1/2)/2 from rfl]
    change (A/(H^2+Real.pi^2*(2*(k:ℝ)+3)^2))^p = _
    rw [eq, mul_rpow (by dsimp [A]; positivity) (by positivity), inv_rpow (by positivity),wz]
  rw [e,div_eq_mul_inv]
  exact mul_le_mul (base_bound hN hH hp9 hp10)
    (inv_anti₀ (by positivity) power) (by positivity) (by norm_num)

private theorem reciprocal_products :
    HasSum (fun k : ℕ => ((k+1:ℕ):ℝ)⁻¹ - ((k+2:ℕ):ℝ)⁻¹) 1 := by
  have nonneg (k : ℕ) : 0 ≤ ((k+1:ℕ):ℝ)⁻¹ - ((k+2:ℕ):ℝ)⁻¹ := by
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast (show k+1 ≤ k+2 by omega)))
  rw [hasSum_iff_tendsto_nat_of_nonneg nonneg]
  simp_rw [show ∀ k : ℕ, k+2 = (k+1)+1 from fun _ => rfl, sum_range_sub']
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [Nat.zero_add, Nat.cast_one, inv_one, sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1:ℝ))).sub h

/-- A uniform summable bound for all odd modes beyond the first.
The constant 1/600 leaves room in both the even and odd sign estimates. -/
theorem sum_higher_modes {N : ℕ} (hN : 400 ≤ N) {H : ℝ} (hH : H^2 ≤ (81/16)*(N:ℝ)) :
    Summable (weight N H) ∧ (∑' k, weight N H k) ≤ 1/600 := by
  let f (k : ℕ) := if k = 0 then (1/1000:ℝ)
    else (1/1500)*((k:ℝ)⁻¹-((k:ℝ)+1)⁻¹)
  have S : HasSum f (1/600) := by
    have h : HasSum (fun k : ℕ => f (k+1)) ((1/1500:ℝ)*1) := by
      apply (reciprocal_products.mul_left _).congr_fun
      intro k
      simp [f]
      ring
    have hs := (hasSum_nat_add_iff (f := f) 1).mp h
    have zero : f 0 = 1/1000 := by simp [f]
    simpa only [sum_range_one, zero, show (1/1500:ℝ)*1+1/1000=1/600 by norm_num] using hs
  have b (k : ℕ) : weight N H k ≤ f k := by
    have v := mode_bound hN hH k
    by_cases hz : k = 0
    · subst k; simpa [f] using v
    · have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      rw [show f k = (1/1500:ℝ)/((k:ℝ)*((k:ℝ)+1)) by simp only [f,ite_eq_right hz]; field_simp; ring]
      apply v.trans
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg kp.le (sub_nonneg.mpr k1)]
  have s := S.summable.of_nonneg_of_le (fun k => by unfold weight; positivity) b
  exact ⟨s, (s.tsum_le_tsum b S.summable).trans_eq S.tsum_eq⟩

end GLZ.PoissonWeights
