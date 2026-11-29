module

public import GLZ.SaddleTransformRotation
public import GLZ.SaddleClockBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The square-root phase of the paired Jacobian shifts the Gamma
carrier from the integer shape to the half-integer oscillation clock. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

theorem complexCpowHalf_polar {z : ℂ} (hz : z ≠ 0) :
    z^(1/2:ℂ) = (Real.sqrt ‖z‖:ℂ)*Complex.exp (((z.arg/2:ℝ):ℂ)*I) := by
  have e : Complex.log z = (Real.log ‖z‖:ℂ)+(z.arg:ℂ)*I := by
    apply Complex.ext
    · simp only [Complex.log_re,add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
        zero_mul,sub_zero,add_zero]
    · simp only [Complex.log_im,add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,
        mul_one,zero_mul,add_zero,zero_add]
  rw [Complex.cpow_def_of_ne_zero hz,e,show
    ((Real.log ‖z‖:ℂ)+(z.arg:ℂ)*I)*(1/2:ℂ) =
      ((Real.log ‖z‖/2:ℝ):ℂ)+(((z.arg/2:ℝ):ℂ)*I) by push_cast; ring,
    Complex.exp_add,← ofReal_exp,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 3 <;> ring

theorem saddleLaplaceScale_mul_real (C : ℂ) (r : ℝ) :
    saddleLaplaceScale (C*(r:ℂ)) = saddleLaplaceScale C/(r:ℂ) := by
  simp only [saddleLaplaceScale,div_eq_mul_inv,mul_inv_rev]
  ring

theorem norm_saddleLaplaceScale (C : ℂ) : ‖saddleLaplaceScale C‖ = ‖C‖⁻¹ := by
  rw [saddleLaplaceScale,norm_div,norm_I,one_div]

theorem saddleLaplaceScale_carrier {C : ℂ} (hC : C ≠ 0) (N : ℕ) :
    Complex.exp (((C.arg/2:ℝ):ℂ)*I)*(saddleLaplaceScale C)^(N+1) =
      ((‖C‖:ℂ)^(N+1))⁻¹*
        (I^(N+1)*Complex.exp (-((((N:ℝ)+1/2)*C.arg:ℝ):ℂ)*I)) := by
  let θ := C.arg
  let a : ℂ := ((θ/2:ℝ):ℂ)*I
  let b : ℂ := -(θ:ℂ)*I
  have e : Complex.exp a*Complex.exp ((N+1:ℕ)*b) =
      Complex.exp (-((((N:ℝ)+1/2)*θ:ℝ):ℂ)*I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold a b
    push_cast
    ring
  rw [saddleLaplaceScale_arg hC,div_pow,mul_pow,div_eq_mul_inv,← Complex.exp_nat_mul]
  change Complex.exp a*(I^(N+1)*Complex.exp ((N+1:ℕ)*b)*((‖C‖:ℂ)^(N+1))⁻¹) = _
  calc
    _ = ((‖C‖:ℂ)^(N+1))⁻¹*(I^(N+1)*(Complex.exp a*Complex.exp ((N+1:ℕ)*b))) := by ring
    _ = _ := by rw [e] <;> rfl

theorem saddleLaplaceScale_probe_carrier {C : ℂ} (hC : C ≠ 0) {N j : ℕ} (hj : j ≤ N/2)
    (harg : C.arg = saddleTarget N j) :
    Complex.exp (((C.arg/2:ℝ):ℂ)*I)*(saddleLaplaceScale C)^(N+1) =
      ((‖C‖:ℂ)^(N+1))⁻¹*((-1:ℂ)^j*I) := by
  rw [saddleLaplaceScale_carrier hC,harg,saddleProbe_carrier hj]

end GLZ.PositivePhase
