module

public import GLZ.BarnesRotatedLocalEstimate
public import GLZ.FiniteContourIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-! Integral bounds for the rotated central segment and the original
tails of the Barnes integral. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory

private theorem gaussian_even_power_integrable {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n*Real.exp (-d*t^2)) (Ioi 0) := by
  have H := integrableOn_rpow_mul_exp_neg_mul_sq hd (s := (n:ℝ)) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast] using H

private theorem gaussian_power_four_mass {d : ℝ} (hd : 0 < d) :
    (∫ x in Ioi (0:ℝ), x^4*Real.exp (-d*x^2)) =
      (3/8)*Real.sqrt Real.pi/((d^2)*Real.sqrt d) := by
  have H := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4) (b := d) (by norm_num) (by norm_num) hd
  have G : Real.Gamma (5/2) = (3/4)*Real.sqrt Real.pi := by
    rw [show (5/2:ℝ) = (3/2)+1 by norm_num,Real.Gamma_add_one (by norm_num),
      show (3/2:ℝ) = (1/2)+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  norm_num [Real.rpow_natCast,G] at H
  simp only [neg_mul]
  rw [H,show (-(5/2):ℝ) = -(2+1/2) by norm_num,Real.rpow_neg hd.le,Real.rpow_add hd,Real.rpow_two,
    ← Real.sqrt_eq_rpow]
  ring

private theorem gaussian_power_six_mass {d : ℝ} (hd : 0 < d) :
    (∫ x in Ioi (0:ℝ), x^6*Real.exp (-d*x^2)) =
      (15/16)*Real.sqrt Real.pi/((d^3)*Real.sqrt d) := by
  have H := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 6) (b := d) (by norm_num) (by norm_num) hd
  have G : Real.Gamma (7/2) = (15/8)*Real.sqrt Real.pi := by
    rw [show (7/2:ℝ) = (5/2)+1 by norm_num,Real.Gamma_add_one (by norm_num),
      show (5/2:ℝ) = (3/2)+1 by norm_num,Real.Gamma_add_one (by norm_num),
      show (3/2:ℝ) = (1/2)+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
    ring
  norm_num [Real.rpow_natCast,G] at H
  simp only [neg_mul]
  rw [H,show (-(7/2):ℝ) = -(3+1/2) by norm_num,Real.rpow_neg hd.le,Real.rpow_add hd,
    show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast,← Real.sqrt_eq_rpow]
  ring

private theorem barnes_symmetric_interval {f : ℝ → ℂ} (c : Continuous f) (d : ℝ) :
    (∫ t in -d..d, f t) = ∫ t in (0:ℝ)..d, f t+f (-t) := by
  have e := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := d)
  rw [neg_zero] at e
  have i : IntervalIntegrable (fun t => f (-t)) volume 0 d := (c.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) i,e,
    add_comm,intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]

private theorem barnes_rotated_segment_comparison {z v : ℂ} (hz : 0 < ‖z‖)
    (hv : ‖v‖ = 1) (hs : z*v^2 = (‖z‖:ℂ)) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    let R := ‖z‖
    let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
    let H (x : ℝ) : ℂ := Real.exp (-R*x^2/2)
    let d := R/3
    let S := Real.sqrt Real.pi
    ‖(∫ t in -(3/4:ℝ)..3/4, F (v*(t:ℂ)))-(∫ t in -(3/4:ℝ)..3/4, H t)‖ ≤
      (9/200)*R*((3/4)*S/(d^2*Real.sqrt d))+(81/2500)*R^2*((15/8)*S/(d^3*Real.sqrt d)) := by
  let R := ‖z‖
  let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
  let H (x : ℝ) : ℂ := Real.exp (-R*x^2/2)
  let d := R/3
  let S := Real.sqrt Real.pi
  let G (x : ℝ) := ((9/200)*R*x^4+(81/2500)*R^2*x^6)*Real.exp (-d*x^2)
  have hd : 0 < d := div_pos hz (by norm_num)
  have cf : Continuous (fun t : ℝ => F (v*(t:ℂ))) := by unfold F complexBarnesAction; fun_prop
  have cg : Continuous H := by unfold H; fun_prop
  have E (x : ℝ) : H (-x) = H x := by simp only [H,neg_sq]
  have i₄ := (gaussian_even_power_integrable hd 4).const_mul ((9/200)*R)
  have i₆ := (gaussian_even_power_integrable hd 6).const_mul ((81/2500)*R^2)
  have eq : G = fun x => ((9/200)*R)*(x^4*Real.exp (-d*x^2))+((81/2500)*R^2)*(x^6*Real.exp (-d*x^2)) := by
    funext x
    unfold G
    ring
  have iG : IntegrableOn G (Ioi 0) := by rw [eq]; exact i₄.add i₆
  have mg : 2*(∫ t in Ioi (0:ℝ), G t) =
      (9/200)*R*((3/4)*S/(d^2*Real.sqrt d))+(81/2500)*R^2*((15/8)*S/(d^3*Real.sqrt d)) := by
    rw [eq,integral_add i₄ i₆,integral_const_mul,integral_const_mul,
      gaussian_power_four_mass hd,gaussian_power_six_mass hd]
    unfold S
    ring
  change ‖(∫ t in -(3/4:ℝ)..3/4, F (v*(t:ℂ)))-(∫ t in -(3/4:ℝ)..3/4, H t)‖ ≤ _
  rw [barnes_symmetric_interval cf (3/4),barnes_symmetric_interval cg (3/4),← mg]
  simp only [ofReal_neg,mul_neg,E]
  let V (t : ℝ) := (F (v*(t:ℂ))+F (-(v*(t:ℂ))))/2-H t
  have cv : Continuous V := by unfold V F H complexBarnesAction; fun_prop
  have J : (∫ t in (0:ℝ)..3/4, F (v*(t:ℂ))+F (-(v*(t:ℂ))))-(∫ t in (0:ℝ)..3/4, H t+H t) =
      2*(∫ t in (0:ℝ)..3/4, V t) := by
    have c₁ : Continuous (fun t : ℝ => F (v*(t:ℂ))+F (-(v*(t:ℂ)))) := by unfold F complexBarnesAction; fun_prop
    have i₁ := c₁.intervalIntegrable (μ := volume) (0:ℝ) (3/4)
    have i₂ : IntervalIntegrable (fun t => H t+H t) volume 0 (3/4) := (cg.add cg).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub i₁ i₂]
    apply intervalIntegral.integral_congr
    intro t _
    unfold V
    ring
  rw [J,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 3/4)]
  apply (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) (3/4))) V).trans
  calc
    _ ≤ ∫ t in Ioc (0:ℝ) (3/4), G t := by
      apply setIntegral_mono_on (cv.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (iG.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro t ht
      have h := barnes_rotated_local_pointwise hv hs hb (show |t| ≤ 3/4 by rw [abs_of_pos ht.1]; exact ht.2)
      dsimp only at h
      change ‖V t‖ ≤ G t
      convert h using 1
      unfold G d
      congr 2
      ring
    _ ≤ _ := by
      apply setIntegral_mono_set iG _ (Eventually.of_forall (fun _ ht => Ioc_subset_Ioi_self ht))
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
      unfold G
      positivity

theorem barnes_rotated_segment_normalized {z v : ℂ} (hz : 0 < ‖z‖)
    (hv : ‖v‖ = 1) (hs : z*v^2 = (‖z‖:ℂ)) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    let R := ‖z‖
    let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
    let H (x : ℝ) : ℂ := Real.exp (-R*x^2/2)
    (Real.sqrt R/Real.sqrt (2*Real.pi))*
      ‖(∫ t in -(3/4:ℝ)..3/4, F (v*(t:ℂ)))-(∫ t in -(3/4:ℝ)..3/4, H t)‖ ≤ (5/2)/R := by
  let R := ‖z‖
  let d := R/3
  let D := Real.sqrt d
  let S := Real.sqrt Real.pi
  let C := Real.sqrt (2*Real.pi)
  have dp : 0 < d := by unfold d; positivity
  have Dp : 0 < D := Real.sqrt_pos.mpr dp
  have Sp : 0 < S := Real.sqrt_pos.mpr Real.pi_pos
  have C₀ : C = Real.sqrt 2*S := Real.sqrt_mul (by norm_num) _
  have r : R = 3*d := by unfold d; ring
  have Rs : Real.sqrt R = Real.sqrt 3*D := by rw [r,Real.sqrt_mul (by norm_num)]
  have dD : d = D^2 := (Real.sq_sqrt dp.le).symm
  have K : Real.sqrt 3/Real.sqrt 2 ≤ (5/4:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  apply (mul_le_mul_of_nonneg_left (barnes_rotated_segment_comparison hz hv hs hb)
    (show 0 ≤ Real.sqrt R/C by unfold C; positivity)).trans
  change (Real.sqrt R/C)*((9/200)*R*((3/4)*S/(d^2*D))+
    (81/2500)*R^2*((15/8)*S/(d^3*D))) ≤ _
  have E : (Real.sqrt R/C)*((9/200)*R*((3/4)*S/(d^2*D))+
    (81/2500)*R^2*((15/8)*S/(d^3*D))) = (243/125)*(Real.sqrt 3/Real.sqrt 2)/R := by
    rw [Rs,C₀,r,dD]
    field_simp [Dp.ne',Sp.ne',show Real.sqrt 2 ≠ 0 by positivity]
    ring
  rw [E]
  apply div_le_div_of_nonneg_right _ hz.le
  linarith only [K]

theorem norm_integral_sub_central_le {f : ℝ → ℂ} {e : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (if₀ : Integrable f) (if₁ : IntegrableOn (fun x => f (-x)) (Ioi d))
    (ie : IntegrableOn e (Ioi d)) (hf : ∀ t ∈ Ioi d, ‖f t‖ ≤ e t ∧ ‖f (-t)‖ ≤ e t) :
    ‖(∫ t, f t)-(∫ t in -d..d, f t)‖ ≤ 2*(∫ t in Ioi d, e t) := by
  have hneg : -d ≤ d := by linarith only [hd]
  have E := intervalIntegral.integral_Iic_add_Ioi (b := d) if₀.integrableOn if₀.integrableOn
  have I : (∫ t in Iic d, f t) = (∫ t in Iic (-d), f t)+(∫ t in -d..d, f t) := by
    rw [intervalIntegral.integral_of_le hneg,← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      if₀.integrableOn if₀.integrableOn,Iic_union_Ioc_eq_Iic hneg]
  rw [I,← integral_comp_neg_Ioi] at E
  rw [← E,show (∫ t in Ioi d, f (-t))+(∫ t in -d..d, f t)+(∫ t in Ioi d, f t)-
      (∫ t in -d..d, f t) = (∫ t in Ioi d, f (-t))+(∫ t in Ioi d, f t) by abel]
  apply (norm_add_le _ _).trans
  have F : ‖∫ t in Ioi d, f t‖ ≤ ∫ t in Ioi d, e t :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on if₀.norm.integrableOn ie measurableSet_Ioi (fun t ht => (hf t ht).1))
  have G : ‖∫ t in Ioi d, f (-t)‖ ≤ ∫ t in Ioi d, e t :=
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_on if₁.norm ie measurableSet_Ioi (fun t ht => (hf t ht).2))
  exact (add_le_add G F).trans_eq (by ring)

end GLZ.WaveNodes
