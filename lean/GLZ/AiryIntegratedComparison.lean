module

public import GLZ.PositiveCubicScale
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The pointwise Airy comparison is integrated over the common slant.
The two tails are bounded separately by explicit decaying integrals. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter

noncomputable def slantKernelError (ν β t v : ℝ) : ℝ :=
  let z := (v:ℂ)+((β+v:ℝ):ℂ)*I
  Real.exp (-t*(ν*v^3/3+(4/Real.pi)*Real.sin β*v^2))*(t*‖z‖^5*Real.cosh ‖z‖/60)

noncomputable def turningContourError (ν β t : ℝ) : ℝ :=
  let L := Real.pi/2-β
  t*β^6*Real.cosh β/360+
    Real.sqrt 2*(∫ v in (0:ℝ)..L, slantKernelError ν β t v)+
    Real.exp (-(2*t*ν)*L)/(2*t*ν)+
    Real.sqrt 2*(∫ v in Ioi L, Real.exp (-((2/3)*t)*v^3))

private theorem norm_one_add_I : ‖(1+I:ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  norm_num [add_re,add_im]

private theorem norm_cubic_tail_le {ν β t L : ℝ} (hβ : 0 ≤ β)
    (ht : 0 < t) (hμ : 2*(1-ν) ≤ β^2) (hL : 0 ≤ L) :
    let F := fun v : ℝ => turningCubicKernel ν t ((v:ℂ)+((β+v:ℝ):ℂ)*I)
    IntegrableOn F (Ioi 0) ∧
      ‖∫ v in Ioi L, F v‖ ≤ ∫ v in Ioi L, Real.exp (-((2/3)*t)*v^3) := by
  let F (v : ℝ) := turningCubicKernel ν t ((v:ℂ)+((β+v:ℝ):ℂ)*I)
  let M (v : ℝ) := Real.exp (-((2/3)*t)*v^3)
  have p : 0 < (2/3)*t := by positivity
  have IM : IntegrableOn M (Ioi 0) := by
    simpa only [M,Real.rpow_zero,one_mul,Real.rpow_natCast,show (3:ℝ) = (3:ℕ) by norm_num] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 3) (s := 0) (b := (2/3)*t)
        (by norm_num) (by norm_num) p
  have c : Continuous F := by unfold F turningCubicKernel cubicContourAction; fun_prop
  have R (v : ℝ) (hv : 0 ≤ v) : ‖F v‖ ≤ M v := by
    unfold F M turningCubicKernel cubicContourAction
    rw [Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,cubic_slant_real,Real.exp_le_exp]
    have A := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ) hv
    have B := mul_nonneg hβ (sq_nonneg v)
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ht.le A,mul_nonneg ht.le B]
  have J : IntegrableOn F (Ioi 0) := IM.mono' c.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv => R v hv.le)
  refine ⟨J,(norm_integral_le_integral_norm _).trans ?_⟩
  have sub : Ioi L ⊆ Ioi 0 := Ioi_subset_Ioi hL
  exact setIntegral_mono_on ((J.mono_set sub).norm) (IM.mono_set sub) measurableSet_Ioi
    (fun v hv => R v (hL.trans hv.le))

theorem abs_schlafli_sub_turningCubic {A B b β t : ℝ} (ht : 0 < t)
    (hν₀ : 0 < reflectionNu A B b) (hν : reflectionNu A B b = Real.cos β)
    (hβ : β ∈ Icc (0:ℝ) (Real.pi/2)) :
    let ν := reflectionNu A B b
    |(schlafliContour ν t).im-(turningCubicIntegral ν t β).im| ≤ turningContourError ν β t := by
  let ν := reflectionNu A B b
  let L := Real.pi/2-β
  have L₀ : 0 ≤ L := sub_nonneg.mpr hβ.2
  let F := schlafliKernel ν t
  let K := turningCubicKernel ν t
  let Y (v : ℝ) : ℂ := (v:ℂ)+((β+v:ℝ):ℂ)*I
  let Z (y : ℝ) : ℂ := (y:ℂ)*I
  let M := slantKernelError ν β t
  let H := (∫ v in Ioi L, F ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I))
  let C := ∫ v in Ioi L, K (Y v)
  have f₀ : Continuous F := by unfold F schlafliKernel schlafliAction; fun_prop
  have k₀ : Continuous K := by unfold K turningCubicKernel cubicContourAction; fun_prop
  have cY : Continuous Y := by unfold Y; fun_prop
  have cZ : Continuous Z := by unfold Z; fun_prop
  have cM : Continuous M := by unfold M slantKernelError; fun_prop
  have hμ : 2*(1-ν) ≤ β^2 := by
    have Q := Real.one_sub_sq_div_two_le_cos (x := β)
    linarith only [Q,show ν = Real.cos β from hν]
  have H₀ := norm_schlafli_horizontal_tail_le hν₀ ht L
  obtain ⟨iK,cTail⟩ := norm_cubic_tail_le hβ.1 ht hμ L₀
  have hK : (∫ v in Ioi (0:ℝ), K (Y v)) = (∫ v in (0:ℝ)..L, K (Y v))+C :=
    (intervalIntegral.integral_interval_add_Ioi iK (iK.mono_set (Ioi_subset_Ioi L₀))).symm
  have K₁ : turningCubicIntegral ν t β =
      (∫ y in (0:ℝ)..β, K (Z y))*I+
      (∫ v in (0:ℝ)..L, K (Y v))*(1+I)+C*(1+I) := by
    unfold turningCubicIntegral
    change (∫ y in (0:ℝ)..β, K (Z y))*I+(∫ v in Ioi (0:ℝ), K (Y v))*(1+I) = _
    rw [hK,add_mul,add_assoc]
  have F₁ := schlafliContour_im_eq_slant hν₀ ht hβ.2
  change (schlafliContour ν t).im =
    ((∫ y in (0:ℝ)..β, F (Z y))*I+(∫ v in (0:ℝ)..L, F (Y v))*(1+I)+H).im at F₁
  let V := (∫ y in (0:ℝ)..β, (F (Z y)-K (Z y)))*I
  let S := (∫ v in (0:ℝ)..L, (F (Y v)-K (Y v)))*(1+I)
  have eq : (schlafliContour ν t).im-(turningCubicIntegral ν t β).im =
      (V+S+H-(C*(1+I))).im := by
    unfold V S
    have i₁ : IntervalIntegrable (fun y => F (Z y)) volume 0 β := (f₀.comp cZ).intervalIntegrable 0 β
    have i₂ : IntervalIntegrable (fun y => K (Z y)) volume 0 β := (k₀.comp cZ).intervalIntegrable 0 β
    have i₃ : IntervalIntegrable (fun v => F (Y v)) volume 0 L := (f₀.comp cY).intervalIntegrable 0 L
    have i₄ : IntervalIntegrable (fun v => K (Y v)) volume 0 L := (k₀.comp cY).intervalIntegrable 0 L
    rw [F₁,K₁,intervalIntegral.integral_sub i₁ i₂,intervalIntegral.integral_sub i₃ i₄]
    simp only [add_im,sub_im,mul_im,sub_re]
    ring
  have V₀ : ‖V‖ ≤ t*β^6*Real.cosh β/360 := by
    let f (y : ℝ) := F (Z y)-K (Z y)
    let p (y : ℝ) := (t*Real.cosh β/60)*y^5
    have cf : Continuous f := (f₀.comp cZ).sub (k₀.comp cZ)
    have cp : Continuous p := by unfold p; fun_prop
    have P (y : ℝ) (hy : y ∈ Icc (0:ℝ) β) : ‖f y‖ ≤ p y := by
      have q := norm_turning_kernels_vertical (ν := ν) ht.le hy.1
      have z : (Real.cosh y) ≤ Real.cosh β :=
        Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hy.1,abs_of_nonneg hβ.1]; exact hy.2)
      apply q.trans
      have h := mul_le_mul_of_nonneg_left z (mul_nonneg ht.le (pow_nonneg hy.1 5))
      unfold p
      linarith only [h]
    change ‖(∫ y in (0:ℝ)..β, f y)*I‖ ≤ _
    rw [norm_mul,norm_I,mul_one]
    refine ((intervalIntegral.norm_integral_le_integral_norm hβ.1).trans
      (intervalIntegral.integral_mono_on hβ.1 (cf.norm.intervalIntegrable 0 β)
        (cp.intervalIntegrable 0 β) P)).trans_eq ?_
    unfold p
    rw [intervalIntegral.integral_const_mul,integral_pow (n := 5)]
    norm_num
    ring
  have S₀ : ‖S‖ ≤ Real.sqrt 2*(∫ v in (0:ℝ)..L, M v) := by
    let f (v : ℝ) := F (Y v)-K (Y v)
    have cf : Continuous f := (f₀.comp cY).sub (k₀.comp cY)
    have P (v : ℝ) (hv : v ∈ Icc (0:ℝ) L) : ‖f v‖ ≤ M v := by
      have U : β+v ≤ Real.pi/2 := by unfold L at hv; linarith only [hv.2]
      exact norm_turning_kernels_slant hν ht.le hβ.1 hv.1 U
    have u := (intervalIntegral.norm_integral_le_integral_norm (μ := volume) L₀ (f := f)).trans
      (intervalIntegral.integral_mono_on L₀ (cf.norm.intervalIntegrable 0 L) (cM.intervalIntegrable 0 L) P)
    change ‖(∫ v in (0:ℝ)..L, f v)*(1+I)‖ ≤ _
    rw [norm_mul,norm_one_add_I,mul_comm _ (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left u (Real.sqrt_nonneg _)
  have T₀ : ‖C*(1+I)‖ ≤ Real.sqrt 2*(∫ v in Ioi L, Real.exp (-((2/3)*t)*v^3)) := by
    rw [norm_mul,norm_one_add_I,mul_comm _ (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left cTail (Real.sqrt_nonneg _)
  change |(schlafliContour ν t).im-(turningCubicIntegral ν t β).im| ≤ turningContourError ν β t
  rw [eq]
  have Q := (Complex.abs_im_le_norm (V+S+H-(C*(1+I)))).trans
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add V₀ S₀)) H₀)) T₀))
  exact Q

theorem abs_schlafli_sub_airy {A B b β t γ : ℝ} (ht : 0 < t)
    (hg : 0 < γ) (hc : t*γ^3 = 1)
    (hν₀ : 0 < reflectionNu A B b) (hν : reflectionNu A B b = Real.cos β)
    (hβ : β ∈ Icc (0:ℝ) (Real.pi/2)) :
    let ν := reflectionNu A B b
    |(schlafliContour ν t).im-γ*GLZ.AirySeries.rayValue (2*t*(1-ν)*γ)| ≤ turningContourError ν β t := by
  have hn : reflectionNu A B b ≤ 1 := by rw [hν]; exact Real.cos_le_one β
  dsimp only
  rw [← turningCubicIntegral_im hn ht hg hc hβ.1]
  exact abs_schlafli_sub_turningCubic ht hν₀ hν hβ

end GLZ.PositivePhase
