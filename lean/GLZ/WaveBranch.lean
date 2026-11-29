module

public import GLZ.WaveCarrier
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Relative weights for the fast and slow residue branches. The difference
from one is bounded on the cancellation scale used for odd orders. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory

theorem logScale_difference {b a r : ℝ} (hb : 0 < b) (hle : b ≤ a) (hr : 0 < r) :
    0 ≤ logScale b r-logScale a r ∧ logScale b r-logScale a r ≤ Real.log a-Real.log b := by
  have d := NegativeClock.log_normalizer_difference hb hle
  have nz (x : ℝ) : NegativeClock.normalizer x ≠ 0 := (Real.exp_pos _).ne'
  simp only [logScale, Real.log_mul (nz _) hr.ne']
  constructor <;> linarith [d.1,d.2]

theorem logScale_reciprocal_difference {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    0 ≤ logScale a⁻¹ r-logScale a r ∧ logScale a⁻¹ r-logScale a r ≤ 2*Real.log a := by
  have h := logScale_difference (inv_pos.mpr (zero_lt_one.trans ha))
    ((inv_le_one_of_one_le₀ ha.le).trans ha.le) hr
  rw [Real.log_inv] at h
  exact ⟨h.1,by linarith [h.2]⟩

private theorem frequency_log_derivative (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => Complex.log (positiveFrequency u k))
      (positiveFrequency x k)⁻¹ x := by
  let W := positiveFrequency x k
  have wr : 0 < W.re := by simpa only [W, positiveFrequency_re]
  have slit : W ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    exact Or.inl wr
  have D : HasDerivAt (fun u : ℝ => positiveFrequency u k) 1 x := by
    exact (ofRealCLM.hasDerivAt.add_const _)
  simpa only [one_mul, mul_one] using! (Complex.hasDerivAt_log slit).comp x D

theorem norm_log_difference {H H' : ℝ} (hH : 0 < H) (hh : H ≤ H') (k : ℕ) :
    ‖Complex.log (positiveFrequency H' k)-Complex.log (positiveFrequency H k)‖ ≤ (H'-H)/H := by
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun x : ℝ => Complex.log (positiveFrequency x k))
    (f' := fun x : ℝ => (positiveFrequency x k)⁻¹) (C := H⁻¹)
    (a := H) (b := H') (fun x hx => (frequency_log_derivative k (hH.trans_le hx.1)).hasDerivWithinAt)
    (fun x hx => by
      rw [norm_inv]
      apply inv_anti₀ hH
      calc
        H ≤ x := hx.1
        _ = (positiveFrequency x k).re := (positiveFrequency_re x k).symm
        _ ≤ _ := re_le_norm _)
    H' ⟨hh,le_rfl⟩
  simpa only [div_eq_mul_inv, mul_comm] using e

theorem log_difference_re_nonneg {H H' : ℝ} (hH : 0 ≤ H) (hh : H ≤ H') (k : ℕ) :
    0 ≤ (Complex.log (positiveFrequency H' k)-Complex.log (positiveFrequency H k)).re := by
  rw [sub_re, log_re, log_re, sub_nonneg]
  apply Real.log_le_log (norm_pos_iff.mpr (positiveFrequency_ne H k))
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
  rw [norm_positiveFrequency_sq, norm_positiveFrequency_sq]
  exact add_le_add_left (pow_le_pow_left₀ hH hh 2) _

noncomputable def slowExponent (M p H H' : ℝ) (k : ℕ) : ℂ :=
  (M:ℂ)*((p:ℂ)+Complex.log (positiveFrequency H' k)-Complex.log (positiveFrequency H k))

noncomputable def slowRatio (M p H H' : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (-slowExponent M p H H' k)

private theorem exponent_geometry {M p H H' : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ p)
    (hH : 0 < H) (hh : H ≤ H') (hgap : H'-H ≤ 2*p) (k : ℕ) :
    let Z := slowExponent M p H H' k
    M*p ≤ Z.re ∧ ‖Z‖ ≤ (1+2/H)*(M*p) ∧ |Z.im| ≤ (2/H)*(M*p) := by
  let L := Complex.log (positiveFrequency H' k)-Complex.log (positiveFrequency H k)
  let Z := slowExponent M p H H' k
  have zEq : Z = (M:ℂ)*((p:ℂ)+L) := by dsimp [Z,L,slowExponent]; ring
  have Ln := norm_log_difference hH hh k
  have Lre := log_difference_re_nonneg hH.le hh k
  change 0 ≤ L.re at Lre
  have Ln' : ‖L‖ ≤ (2*p)/H := Ln.trans (div_le_div_of_nonneg_right hgap hH.le)
  change M*p ≤ Z.re ∧ ‖Z‖ ≤ (1+2/H)*(M*p) ∧ |Z.im| ≤ (2/H)*(M*p)
  refine ⟨?_,?_,?_⟩
  · rw [zEq, Complex.mul_re, Complex.add_re]
    simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith [mul_nonneg hm Lre]
  · rw [zEq,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
    calc
      _ ≤ M*(‖(p:ℂ)‖+‖L‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hm
      _ ≤ M*(p+(2*p)/H) := by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hp]; gcongr
      _ = _ := by ring
  · rw [zEq,Complex.mul_im,Complex.add_im]
    simp only [ofReal_re, ofReal_im, zero_add, zero_mul, add_zero, abs_mul,abs_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm L).trans Ln') hm).trans_eq (by ring)

theorem slowRatio_norm_le {M p H H' : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ p)
    (hH : 0 < H) (hh : H ≤ H') (hgap : H'-H ≤ 2*p) (k : ℕ) :
    ‖slowRatio M p H H' k‖ ≤ Real.exp (-(M*p)) := by
  rw [slowRatio,norm_exp,neg_re]
  exact Real.exp_le_exp.mpr (neg_le_neg (exponent_geometry hm hp hH hh hgap k).1)

private theorem norm_exp_difference {z : ℂ} {l : ℝ} (hl : 0 < l) (hz : l ≤ z.re) :
    ‖1-Complex.exp (-z)‖ ≤ ‖z‖*((1-Real.exp (-l))/l) := by
  have zn : z ≠ 0 := fun e => hl.not_ge (by rw [e,zero_re] at hz; exact hz)
  have I : (∫ t : ℝ in 0..1, Complex.exp (-z*(t:ℂ))) = (1-Complex.exp (-z))/z := by
    rw [integral_exp_mul_complex (neg_ne_zero.mpr zn)]
    simp only [ofReal_one, ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
    ring
  have Cr : Continuous (fun t : ℝ => Real.exp (-l*t)) := by fun_prop
  have Cc : Continuous (fun t : ℝ => ‖Complex.exp (-z*(t:ℂ))‖) := by fun_prop
  have R : (∫ t : ℝ in 0..1, Real.exp (-l*t)) = (1-Real.exp (-l))/l := by
    have D (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-l*u)/(-l)) (Real.exp (-l*t)) t := by
      have D := (((hasDerivAt_id t).const_mul (-l)).exp).div_const (-l)
      exact D.congr_deriv (by simp [hl.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => D t) (Cr.intervalIntegrable (μ := volume) _ _)]
    simp only [mul_one,mul_zero,Real.exp_zero]
    ring
  have C : (∫ t : ℝ in 0..1, ‖Complex.exp (-z*(t:ℂ))‖) ≤ ∫ t : ℝ in 0..1, Real.exp (-l*t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Cc.intervalIntegrable (μ := volume) _ _) (Cr.intervalIntegrable (μ := volume) _ _)
    intro t ht
    rw [norm_exp,Complex.mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) ht.1)
  have e : 1-Complex.exp (-z) = z*(∫ t : ℝ in 0..1, Complex.exp (-z*(t:ℂ))) := by
    rw [I]
    field_simp
  rw [e,norm_mul,← R]
  exact mul_le_mul_of_nonneg_left
    ((intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans C) (norm_nonneg _)

theorem slowRatio_sub_one_le {M p H H' : ℝ} (hm : 0 < M) (hp : 0 < p)
    (hH : 0 < H) (hh : H ≤ H') (hgap : H'-H ≤ 2*p) (k : ℕ) :
    ‖1-slowRatio M p H H' k‖ ≤ (1+2/H)*(1-Real.exp (-(M*p))) := by
  obtain ⟨re,norm,_⟩ := exponent_geometry hm.le hp.le hH hh hgap k
  have mp := mul_pos hm hp
  have E : 0 ≤ 1-Real.exp (-(M*p)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc
    _ ≤ ‖slowExponent M p H H' k‖*((1-Real.exp (-(M*p)))/(M*p)) :=
      norm_exp_difference mp re
    _ ≤ (1+2/H)*(M*p)*((1-Real.exp (-(M*p)))/(M*p)) :=
      mul_le_mul_of_nonneg_right norm (div_nonneg E mp.le)
    _ = _ := by field_simp

theorem one_add_slowRatio_re {M p H H' : ℝ} (hm : 0 ≤ M) (hp : 0 ≤ p)
    (hH : 8 ≤ H) (hh : H ≤ H') (hgap : H'-H ≤ 2*p) (k : ℕ) :
    (63/100:ℝ) ≤ (1+slowRatio M p H H' k).re := by
  have Hpos : 0 < H := by linarith
  rw [add_re,one_re]
  by_cases e : 1 ≤ M*p
  · have B := (abs_re_le_norm _).trans (slowRatio_norm_le hm hp Hpos hh hgap k)
    have L : Real.exp (-(M*p)) ≤ 37/100 :=
      (Real.exp_le_exp.mpr (by linarith : -(M*p) ≤ -1)).trans (by linarith [Real.exp_neg_one_lt_d9])
    linarith [(abs_le.mp (B.trans L)).1]
  · have t := (exponent_geometry hm hp Hpos hh hgap k).2.2
    have Hq : 2/H ≤ (1/4:ℝ) := (div_le_iff₀ Hpos).mpr (by linarith)
    have t' : |(slowExponent M p H H' k).im| ≤ 1/4 := t.trans
      ((mul_le_mul Hq (le_of_not_ge e) (mul_nonneg hm hp) (by norm_num)).trans_eq (by ring))
    have c : 0 < Real.cos (-(slowExponent M p H H' k).im) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp t').2, Real.pi_gt_d2],
        by linarith [(abs_le.mp t').1, Real.pi_gt_d2]⟩
    have u : 0 ≤ (slowRatio M p H H' k).re := by
      rw [slowRatio,exp_re,neg_im]
      exact (mul_pos (Real.exp_pos _) c).le
    linarith

end GLZ.WaveNodes
