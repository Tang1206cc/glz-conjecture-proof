module

public import GLZ.WaveBranch
public import GLZ.PoissonBounds

/-! The logarithmic wave parameter varies along a real interval. The complex
Gamma argument simultaneously follows the inverse Fourier frequency. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.Binet

noncomputable def parameterRate (u : ℝ) : ℝ :=
  1-Real.exp u*Real.log (1+Real.exp (-u))

noncomputable def parameterArgument (r x u : ℝ) (k : ℕ) : ℂ :=
  (x:ℂ)/positiveFrequency (logScale (Real.exp u) r) k

noncomputable def argumentRate (r u : ℝ) (k : ℕ) : ℂ :=
  (parameterRate u:ℂ)/positiveFrequency (logScale (Real.exp u) r) k

theorem argumentRate_norm_le {r u H : ℝ} (hH : 0 < H) (hw : H ≤ logScale (Real.exp u) r) (k : ℕ) :
    ‖argumentRate r u k‖ ≤ H⁻¹ := by
  let w := positiveFrequency (logScale (Real.exp u) r) k
  have hw' : H ≤ ‖w‖ := hw.trans (by simpa only [w,positiveFrequency_re] using re_le_norm w)
  have p := logNormalizerOnLog_rate u
  change 0 ≤ parameterRate u ∧ parameterRate u ≤ 1 at p
  rw [argumentRate,norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg p.1]
  change parameterRate u/‖w‖ ≤ H⁻¹
  exact (div_le_div_of_nonneg_right p.2 (norm_nonneg _)).trans
    (by simpa only [one_div] using inv_anti₀ hH hw')

theorem parameterArgument_re_pos {r x u : ℝ} (hx : 0 < x) (hw : 0 < logScale (Real.exp u) r) (k : ℕ) :
    0 < (parameterArgument r x u k).re := by
  let w := positiveFrequency (logScale (Real.exp u) r) k
  change 0 < ((x:ℂ)/w).re
  rw [div_eq_mul_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re]
  exact mul_pos hx (div_pos (by simpa only [w,positiveFrequency_re])
    (normSq_pos.mpr (positiveFrequency_ne _ _)))

theorem parameterArgument_norm_le {r x u H : ℝ} (hx : 0 < x) (hH : 0 < H)
    (hw : H ≤ logScale (Real.exp u) r) (k : ℕ) :
    ‖parameterArgument r x u k‖ ≤ x/H := by
  rw [parameterArgument,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hx]
  apply div_le_div_of_nonneg_left hx.le hH
  calc
    _ ≤ logScale (Real.exp u) r := hw
    _ = (positiveFrequency (logScale (Real.exp u) r) k).re := (positiveFrequency_re _ _).symm
    _ ≤ _ := re_le_norm _

private theorem logScale_exp_derivative {r : ℝ} (hr : 0 < r) (u : ℝ) :
    HasDerivAt (fun t : ℝ => logScale (Real.exp t) r) (-parameterRate u) u := by
  have h := ((logNormalizerOnLog_deriv u).add_const (Real.log r)).neg
  have e : (fun t : ℝ => logScale (Real.exp t) r) =
      fun t => -(logNormalizerOnLog t+Real.log r) := by
    funext t
    have p : normalizer (Real.exp t) ≠ 0 := (Real.exp_pos _).ne'
    rw [logScale, Real.log_mul p hr.ne', logNormalizerOnLog]
  rw [e]
  exact h

theorem parameterArgument_derivative {r : ℝ} (hr : 0 < r) (x u : ℝ) (k : ℕ) :
    HasDerivAt (fun t => parameterArgument r x t k)
      (parameterArgument r x u k*argumentRate r u k) u := by
  let W (t : ℝ) := positiveFrequency (logScale (Real.exp t) r) k
  let c : ℂ := (((Real.pi*(2*((k:ℝ)+1)-1):ℝ):ℂ)*I)
  have D : HasDerivAt W (-(parameterRate u:ℂ)) u := by
    have h := (logScale_exp_derivative hr u).ofReal_comp.add_const c
    simpa only [ofReal_neg] using! h
  have nz : W u ≠ 0 := positiveFrequency_ne _ _
  have Q := (D.inv nz).const_mul (x:ℂ)
  have e : (fun t => parameterArgument r x t k) = fun t => (x:ℂ)*(W t)⁻¹ := by
    funext t
    rw [parameterArgument,div_eq_mul_inv]
  rw [e]
  convert Q using 1
  change (x:ℂ)/(W u)*((parameterRate u:ℂ)/(W u)) = (x:ℂ)*(-(-(parameterRate u:ℂ))/(W u)^2)
  field_simp [nz]

private theorem moment_parameter_derivative {f : ℝ → ℂ} {u : ℝ} {m : ℂ} (h : 0 < (f u).re)
    (d : HasDerivAt f (f u*m) u) :
    HasDerivAt (fun t => moment 0 (f t)) (-(moment 1 (f u)*f u)*m) u := by
  have hd := (moment_deriv h 0).comp u d
  simpa only [Function.comp_def,Nat.zero_add,neg_mul,mul_assoc] using! hd

private theorem norm_moment_derivative {z : ℂ} (hz : 0 < z.re) (w : ℂ) :
    ‖-(moment 1 z*z)*w‖ ≤ (1/2:ℝ)*‖w‖ := by
  rw [norm_mul,norm_neg,mul_comm (moment 1 z)]
  exact mul_le_mul_of_nonneg_right (norm_mul_moment_one hz) (norm_nonneg _)

theorem logAmplitude_parameter_derivative {r x u H : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hH : 0 < H) (hw : H ≤ logScale (Real.exp u) r) (k : ℕ) :
    ∃ d : ℂ, HasDerivAt (fun t => logAmplitude (Real.exp t) (parameterArgument r x t k)) d u ∧
      ‖d‖ ≤ 1+(3/2)/H := by
  let B (t : ℝ) : ℂ := Complex.ofReal (Real.exp t)
  let Q (t : ℝ) := parameterArgument r x t k
  let v := argumentRate r u k
  have hb : 0 < Real.exp u := Real.exp_pos _
  have hq : 0 < (Q u).re := parameterArgument_re_pos hx (hH.trans_le hw) k
  have qp : ‖v‖ ≤ H⁻¹ := argumentRate_norm_le hH hw k
  have BD : HasDerivAt B (B u) u := (Real.hasDerivAt_exp u).ofReal_comp
  have QD : HasDerivAt Q (Q u*v) u := parameterArgument_derivative hr x u k
  have BA : HasDerivAt (fun t => B t*Q t) (B u*Q u*(1+v)) u := by
    convert BD.mul QD using 1
    ring
  let C (t : ℝ) := (B t+1)*Q t
  have Cn : B u+1 ≠ 0 := by
    have e : 0 < (B u+1).re := by simp only [B,add_re,ofReal_re,one_re]; positivity
    exact fun h => e.ne' (by rw [h,zero_re])
  have CD : HasDerivAt C (C u*(B u/(B u+1)+v)) u := by
    convert (BD.add_const 1).mul QD using 1
    dsimp only [C]
    field_simp [Cn]
  have reB : 0 < (B u*Q u).re := by
    simpa only [B,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hb hq
  have reC : 0 < (C u).re := by
    simpa only [B,C,mul_re,add_re,add_im,ofReal_re,ofReal_im,one_re,one_im,add_zero,zero_mul,sub_zero]
      using mul_pos (by linarith : 0 < Real.exp u+1) hq
  let dB := -(moment 1 (B u*Q u)*(B u*Q u))*(1+v)
  let dQ := -(moment 1 (Q u)*Q u)*v
  let dC := -(moment 1 (C u)*C u)*(B u/(B u+1)+v)
  have dBd : HasDerivAt (fun t => moment 0 (B t*Q t)) dB u := moment_parameter_derivative reB BA
  have dQd : HasDerivAt (fun t => moment 0 (Q t)) dQ u := moment_parameter_derivative hq QD
  have dCd : HasDerivAt (fun t => moment 0 (C t)) dC u := moment_parameter_derivative reC CD
  refine ⟨dB-dQ-dC, (dBd.sub dQd).sub dCd, ?_⟩
  have f : ‖B u/(B u+1)‖ ≤ 1 := by
    have e : B u/(B u+1) = Complex.ofReal (Real.exp u/(Real.exp u+1)) := by
      dsimp only [B]
      rw [ofReal_div,ofReal_add,ofReal_one]
    rw [e,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have bv := norm_moment_derivative reB (1+v)
  have qv := norm_moment_derivative hq v
  have cv := norm_moment_derivative reC (B u/(B u+1)+v)
  have E1 : ‖(1:ℂ)+v‖ ≤ 1+H⁻¹ :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have E2 : ‖B u/(B u+1)+v‖ ≤ 1+H⁻¹ := (norm_add_le _ _).trans (by linarith)
  have b : ‖dB‖ ≤ (1/2:ℝ)*(1+H⁻¹) := bv.trans (mul_le_mul_of_nonneg_left E1 (by norm_num))
  have q : ‖dQ‖ ≤ (1/2:ℝ)*H⁻¹ := qv.trans (mul_le_mul_of_nonneg_left qp (by norm_num))
  have c : ‖dC‖ ≤ (1/2:ℝ)*(1+H⁻¹) := cv.trans (mul_le_mul_of_nonneg_left E2 (by norm_num))
  calc
    _ ≤ ‖dB-dQ‖+‖dC‖ := norm_sub_le _ _
    _ ≤ ‖dB‖+‖dQ‖+‖dC‖ := by linarith [norm_sub_le dB dQ]
    _ ≤ _ := by rw [div_eq_mul_inv]; linarith

end GLZ.WaveNodes
