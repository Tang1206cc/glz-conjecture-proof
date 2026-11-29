module

public import GLZ.SaddlePhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Bounds on the real part of the saddle value and on the angular
parameter that determines the size of the local inverse neighborhood. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory

noncomputable def saddleValue (W β : ℝ) : ℂ := (realPart β:ℂ)+(W:ℂ)*I

noncomputable def saddleLambda (W m β : ℝ) : ℝ :=
  m*β^2*Real.sin β/‖saddleValue W β‖

theorem realPart_eq_integral (β : ℝ) :
    realPart β = ∫ u in (0:ℝ)..β, 2*u*Real.sin u := by
  have i : IntervalIntegrable (fun u : ℝ => 2*u*Real.sin u) volume 0 β := by
    apply Continuous.intervalIntegrable
    fun_prop
  simpa only [show realPart 0 = 0 by simp [realPart],sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => realPart_deriv u) i).symm

theorem realPart_le_cubic {β : ℝ} (hβ : 0 ≤ β) :
    realPart β ≤ (2/3)*β^3 := by
  rw [realPart_eq_integral]
  have h (u : ℝ) (hu : u ∈ Icc 0 β) : 2*u*Real.sin u ≤ 2*u^2 := by
    have q := mul_le_mul_of_nonneg_left (Real.sin_le hu.1)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu.1)
    nlinarith only [q]
  have i : IntervalIntegrable (fun u : ℝ => 2*u*Real.sin u) volume 0 β := by
    apply Continuous.intervalIntegrable
    fun_prop
  have j : IntervalIntegrable (fun u : ℝ => 2*u^2) volume 0 β := by
    apply Continuous.intervalIntegrable
    fun_prop
  refine (intervalIntegral.integral_mono_on hβ i j h).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  ring

theorem cubic_sine_le_realPart {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    (2/3)*β^2*Real.sin β ≤ realPart β := by
  have bp := hβ.1
  have bp' : β ≤ Real.pi := by linarith only [hβ.2,Real.pi_pos]
  let c := 2*Real.sin β/β
  have h (u : ℝ) (hu : u ∈ Icc 0 β) : c*u^2 ≤ 2*u*Real.sin u := by
    have w : 0 ≤ u/β := div_nonneg hu.1 bp.le
    have w' : u/β ≤ 1 := (div_le_one bp).mpr hu.2
    have Q := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show β ∈ Icc 0 Real.pi from ⟨bp.le,bp'⟩)
      (sub_nonneg.mpr w') w (show 1-u/β+u/β = 1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,div_mul_cancel₀ _ bp.ne'] at Q
    have F := mul_le_mul_of_nonneg_left Q (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu.1)
    unfold c
    convert F using 1 <;> ring
  have i : IntervalIntegrable (fun u : ℝ => c*u^2) volume 0 β := by
    apply Continuous.intervalIntegrable
    fun_prop
  have j : IntervalIntegrable (fun u : ℝ => 2*u*Real.sin u) volume 0 β := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [realPart_eq_integral]
  refine (intervalIntegral.integral_mono_on bp.le i j h).trans' ?_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  unfold c
  field_simp [bp.ne'] <;> ring_nf <;> exact le_rfl

theorem saddleValue_re (W β : ℝ) : (saddleValue W β).re = realPart β := by simp [saddleValue]

theorem saddleValue_im (W β : ℝ) : (saddleValue W β).im = W := by simp [saddleValue]

theorem saddleValue_norm_pos (W : ℝ) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    0 < ‖saddleValue W β‖ := by
  have q := re_le_norm (saddleValue W β)
  rw [saddleValue_re] at q
  exact (realPart_pos hβ).trans_le q

theorem saddleLambda_cut_le {W m β : ℝ} (hm : 0 < m)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleLambda W m β/(4*m) ≤ 3/8 := by
  have L := saddleValue_norm_pos W hβ
  have C := cubic_sine_le_realPart hβ
  have q := re_le_norm (saddleValue W β)
  rw [saddleValue_re] at q
  unfold saddleLambda
  rw [div_div]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right (C.trans q) hm.le
  linarith only [h]

theorem saddleLambda_ge_forty {W m β : ℝ} (hm : 400 ≤ m)
    (hW : 0 ≤ W) (hWβ : W ≤ 614/1000+β^2)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hb : 1/2 ≤ β) :
    40 ≤ saddleLambda W m β := by
  have bp := hβ.1
  have L := saddleValue_norm_pos W hβ
  have U : ‖saddleValue W β‖ ≤ 614/1000+β^2+(2/3)*β^3 := by
    unfold saddleValue
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_I,mul_one,norm_real,norm_real,Real.norm_of_nonneg hW,
      Real.norm_of_nonneg (realPart_pos hβ).le]
    linarith only [hWβ,realPart_le_cubic bp.le]
  have s₀ : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi bp.le (by linarith only [hβ.2,Real.pi_pos])
  unfold saddleLambda
  apply (le_div_iff₀ L).mpr
  rcases le_total β 1 with h | h
  · have β₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hb 3
    have β₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg β)
    have p : β^3 ≤ β := by
      simpa only [pow_one] using pow_le_pow_of_le_one bp.le h (by decide : (1:ℕ) ≤ 3)
    have s : (5/6)*β ≤ Real.sin β := by linarith only [Real.sin_ge_sub_cube bp.le,p]
    have b : 40*‖saddleValue W β‖ ≤ (400*(5/6))*β^3 := by
      have a := mul_le_mul_of_nonneg_left U (by norm_num : (0:ℝ) ≤ 40)
      linarith only [a,β₃,β₂]
    have J := mul_le_mul hm s (by positivity : 0 ≤ (5/6)*β) (by linarith only [hm] : 0 ≤ m)
    have a := mul_le_mul_of_nonneg_right J (sq_nonneg β)
    exact b.trans (by linarith only [a])
  · have b₃ : 1 ≤ β^3 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 3
    have b₂ := mul_le_mul_of_nonneg_right h (sq_nonneg β)
    have s : (1/2)*β ≤ Real.sin β := by
      have e : (1/2:ℝ) ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_four])
      exact (mul_le_mul_of_nonneg_right e bp.le).trans (Real.mul_le_sin bp.le hβ.2.le)
    have b : 40*‖saddleValue W β‖ ≤ (400*(1/2))*β^3 := by
      have a := mul_le_mul_of_nonneg_left U (by norm_num : (0:ℝ) ≤ 40)
      linarith only [a,b₂,b₃]
    have J := mul_le_mul hm s (by positivity : 0 ≤ (1/2)*β) (by linarith only [hm] : 0 ≤ m)
    have a := mul_le_mul_of_nonneg_right J (sq_nonneg β)
    exact b.trans (by linarith only [a])

theorem saddleLambda_ge_twentyThree {W m β : ℝ} (hm : 400 ≤ m) (hW : 0 ≤ W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (h₂ : β ≤ 1/2)
    (hg : (21/4)*Real.pi/(m-1/2) ≤ Real.pi/2-(saddleValue W β).arg) :
    23 ≤ saddleLambda W m β := by
  let L := ‖saddleValue W β‖
  let θ := (saddleValue W β).arg
  let δ := Real.pi/2-θ
  let d := (21/4)*Real.pi/(m-1/2)
  change d ≤ δ at hg
  have Lp : 0 < L := saddleValue_norm_pos W hβ
  have mp : 0 < m := by linarith only [hm]
  have md : 0 < m-1/2 := by linarith only [hm]
  have dp : 0 < d := by unfold d; positivity
  have θ₀ : 0 ≤ θ := arg_nonneg_iff.mpr (by rw [saddleValue_im]; exact hW)
  have δU : δ ≤ Real.pi/2 := by unfold δ; linarith only [θ₀]
  have band : d ≤ 1/16 := by
    unfold d
    apply (div_le_iff₀ md).mpr
    linarith only [hm,Real.pi_lt_four]
  have hsin : Real.sin d ≤ Real.sin δ := Real.monotoneOn_sin
    (show d ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [dp,Real.pi_pos],hg.trans δU⟩)
    (show δ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [dp,hg,Real.pi_pos],δU⟩) hg
  have lin : (999/1000:ℝ)*d ≤ Real.sin d := by
    have d₂ := pow_le_pow_left₀ dp.le band 2
    have b := mul_le_mul_of_nonneg_right d₂ dp.le
    linarith only [b,dp,Real.sin_ge_sub_cube dp.le]
  have md' : (21/4)*Real.pi ≤ m*d := by
    unfold d
    have h : 1 ≤ m/(m-1/2) := (le_div_iff₀ md).mpr (by linarith only [hm])
    have Q := le_mul_of_one_le_left (by positivity : 0 ≤ (21/4)*Real.pi) h
    exact Q.trans_eq (by ring)
  have q : (999/1000)*((21/4)*Real.pi) ≤ m*Real.sin δ := by
    calc
      _ ≤ (999/1000)*(m*d) := mul_le_mul_of_nonneg_left md' (by norm_num)
      _ = m*((999/1000)*d) := by ring
      _ ≤ m*Real.sin δ := mul_le_mul_of_nonneg_left (lin.trans hsin) mp.le
  have βsin : (23/24)*β ≤ Real.sin β := by
    have h := pow_le_pow_left₀ hβ.1.le h₂ 2
    have b := mul_le_mul_of_nonneg_right h hβ.1.le
    linarith only [b,Real.sin_ge_sub_cube hβ.1.le]
  have B : (23/16)*realPart β ≤ β^2*Real.sin β := by
    have a := mul_le_mul_of_nonneg_left (realPart_le_cubic hβ.1.le) (by norm_num : (0:ℝ) ≤ 23/16)
    have b := mul_le_mul_of_nonneg_left βsin (sq_nonneg β)
    linarith only [a,b]
  have ds : L*Real.sin δ = realPart β := by
    unfold δ θ L
    rw [Real.sin_pi_div_two_sub,norm_mul_cos_arg,saddleValue_re]
  have D : (23/16)*(m*Real.sin δ) ≤ saddleLambda W m β := by
    unfold saddleLambda
    apply (le_div_iff₀ Lp).mpr
    have T := mul_le_mul_of_nonneg_left B mp.le
    linear_combination ((23/16)*m)*ds + T
  have E : (23:ℝ) ≤ (23/16)*((999/1000)*((21/4)*Real.pi)) := by
    linarith only [Real.pi_gt_d2]
  exact E.trans ((mul_le_mul_of_nonneg_left q (by norm_num)).trans D)

end GLZ.PositivePhase
