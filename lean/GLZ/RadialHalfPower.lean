module

public import GLZ.BetaRadialCarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The same half-order carrier appears in the radial Beta and Barnes
integrals. Its phase follows from the principal power on a unit ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock

noncomputable def halfPowerCarrier (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (I*((shape N*z.arg:ℝ):ℂ))

theorem halfPowerCarrier_at_integer {N j : ℕ} {z : ℂ}
    (h : shape N*z.arg = (j:ℝ)*Real.pi) : halfPowerCarrier N z = (-1:ℂ)^j := by
  rw [halfPowerCarrier,h,← Complex.exp_pi_mul_I,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem leftBetaRay_unit_arg (H : ℝ) :
    (leftBetaRay H 1).arg = ((H:ℂ)+(Real.pi:ℂ)*I).arg := by
  have e : leftBetaRay H 1 = ((betaClockNorm H)⁻¹:ℝ)*((H:ℂ)+(Real.pi:ℂ)*I) := by
    unfold leftBetaRay
    push_cast
    ring
  rw [e,Complex.arg_real_mul _ (inv_pos.mpr (betaClockNorm_pos H))]

private theorem unit_halfPowerCarrier {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    z^(N+1)/z^(1/2:ℂ) = halfPowerCarrier N z := by
  have zn : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have Z : z = Complex.exp ((z.arg:ℂ)*I) := by
    have q := norm_mul_exp_arg_mul_I z
    rw [hz,ofReal_one,one_mul] at q
    exact q.symm
  have L : Complex.log z = (z.arg:ℂ)*I := by
    apply Complex.ext
    · simp only [Complex.log_re,hz,Real.log_one,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
        zero_mul,sub_zero]
    · simp only [Complex.log_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero]
  have P : z^(N+1) = Complex.exp ((z.arg:ℂ)*I*((N+1:ℕ):ℂ)) := by
    nth_rw 1 [Z]
    rw [← Complex.exp_nat_mul] <;> congr 1 <;> ring
  have H : z^(1/2:ℂ) = Complex.exp ((z.arg:ℂ)*I*(1/2)) := by
    rw [Complex.cpow_def_of_ne_zero zn,L] <;> congr 1 <;> ring
  rw [P,H,← Complex.exp_sub,halfPowerCarrier]
  congr 1
  unfold shape
  push_cast
  ring

theorem radial_half_power_eq {z : ℂ} (hz : ‖z‖ = 1) {B t : ℝ} (Bp : 0 < B) (tp : 0 < t)
    (N : ℕ) :
    z^(N+1)*(t:ℂ)^N/(((B:ℂ)*(z*(t:ℂ)))^(1/2:ℂ)) =
      ((B^(-(1/2):ℝ)*t^(shape N-1):ℝ):ℂ)*halfPowerCarrier N z := by
  let p := (1/2:ℝ)
  let R := B*t
  have Rp : 0 < R := mul_pos Bp tp
  have zn : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have e : (B:ℂ)*(z*(t:ℂ)) = (R:ℂ)*z := by unfold R; push_cast; ring
  have F : ((B:ℂ)*(z*(t:ℂ)))^(1/2:ℂ) = ((R^p:ℝ):ℂ)*z^(1/2:ℂ) := by
    rw [e,Complex.mul_cpow (by
      simpa only [arg_ofReal_of_nonneg Rp.le,zero_add] using z.arg_mem_Ioc)]
    rw [show (1/2:ℂ) = ((p:ℝ):ℂ) by unfold p; norm_num,← ofReal_cpow Rp.le]
  have h₀ : ((R^p:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Rp _).ne'
  have h₁ : z^(1/2:ℂ) ≠ 0 := (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr zn
  have q : t^N/R^p = B^(-p)*t^(shape N-1) := by
    rw [show R = B*t from rfl,Real.mul_rpow Bp.le tp.le,div_eq_mul_inv,mul_inv,
      ← Real.rpow_neg Bp.le,← Real.rpow_neg tp.le,← mul_left_comm,← Real.rpow_natCast,← Real.rpow_add tp]
    congr 2
    unfold p shape
    ring
  rw [F]
  calc
    _ = (z^(N+1)/z^(1/2:ℂ))*((t:ℂ)^N/((R^p:ℝ):ℂ)) := by field_simp [h₀,h₁] <;> ring
    _ = _ := by rw [unit_halfPowerCarrier hz,← ofReal_pow,← ofReal_div,q]; unfold p; ring

end GLZ.WaveNodes
