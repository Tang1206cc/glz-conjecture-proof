module

public import GLZ.WaveGamma
public import GLZ.Binet
public import GLZ.NegativeClock
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Exact removal of the carrier from the interpolated residue. All the
Gamma growth is removed before estimating the complex amplitude. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet

noncomputable def hyperFactor (b r : ℝ) (s : ℂ) : ℂ :=
  Gamma (1+((b:ℂ)+1)*s)*
    regularizedHGFun 0 ({1+((b:ℂ)+1)*s} : Multiset ℂ) ((b*r:ℝ)*s^2)

noncomputable def logAmplitude (b : ℝ) (s : ℂ) : ℂ :=
  moment 0 ((b:ℂ)*s)-moment 0 s-moment 0 (((b:ℂ)+1)*s)

noncomputable def prefactorLog (b : ℝ) : ℝ :=
  (Real.log b-Real.log (b+1))/2-(Real.log (Real.sqrt Real.pi)+Real.log 2/2)

private noncomputable def gammaCore (s : ℂ) : ℂ :=
  (s+1/2)*log s-s+((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)

private theorem log_normalizer {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Real.log (NegativeClock.normalizer b*r) =
      2 + Real.log (b*r) + b*Real.log b-(b+1)*Real.log (b+1) := by
  have ha : 0 < b+1 := by positivity
  rw [NegativeClock.normalizer, Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp,
    Real.log_mul hb.ne' hr.ne', show 1+1/b = (b+1)/b by field_simp,
    Real.log_div ha.ne' hb.ne']
  ring

/-- The exact normalized wave, with the power, exponential, and
Gamma correction displayed separately inside the logarithm. -/
theorem amplitude_eq_normalized {b r : ℝ} (hb : 0 < b) (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    interpolatedAmplitude b r s =
      Complex.exp ((Real.log (NegativeClock.normalizer b*r):ℂ)*s-log s/2+
        (prefactorLog b:ℂ)+logAmplitude b s)*hyperFactor b r s := by
  have hp : 0 < b+1 := by positivity
  have s₀ : s ≠ 0 := fun e => hs.ne' (by rw [e, zero_re])
  have bs : 0 < ((b:ℂ)*s).re := by simpa [mul_re] using mul_pos hb hs
  have B : ((b:ℂ)+1) = ((b+1:ℝ):ℂ) := by push_cast; rfl
  have Bs : 0 < (((b:ℂ)+1)*s).re := by rw [B]; simpa [mul_re] using mul_pos hp hs
  have gb : Gamma (1+((b:ℂ)+1)*s) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re, one_re]; positivity)
  simp only [interpolatedAmplitude, hyperFactor]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (mul_pos hb hr).ne'), cpow_def_of_ne_zero s₀]
  have core (w : ℂ) (hw : 0 < w.re) :
      Gamma (1+w) = Complex.exp (gammaCore w+moment 0 w) := by
    rw [add_comm 1 w, gamma_add_one_binet hw, gammaCore]
  have e :
      Complex.exp (log ((b*r:ℝ):ℂ)*s+log s*(2*s))*
        (Gamma (1+(b:ℂ)*s)/Gamma (1+s)/Gamma (1+((b:ℂ)+1)*s)) =
      Complex.exp ((Real.log (NegativeClock.normalizer b*r):ℂ)*s-log s/2+
        (prefactorLog b:ℂ)+logAmplitude b s) := by
    rw [core _ bs, core _ hs, core _ Bs, ← exp_sub, ← exp_sub, ← exp_add]
    congr 1
    unfold gammaCore logAmplitude prefactorLog
    rw [log_ofReal_mul hb s₀, B, log_ofReal_mul hp s₀,
      ← ofReal_log (mul_pos hb hr).le, log_normalizer hb hr]
    push_cast
    ring
  rw [← e, exp_add]
  symm
  rw [← mul_assoc, mul_assoc
    (Complex.exp (log ((b*r:ℝ):ℂ)*s)*Complex.exp (log s*(2*s)))
    (Gamma (1+(b:ℂ)*s)/Gamma (1+s)/Gamma (1+((b:ℂ)+1)*s)),
    div_mul_cancel₀ _ gb]

end GLZ.WaveNodes
