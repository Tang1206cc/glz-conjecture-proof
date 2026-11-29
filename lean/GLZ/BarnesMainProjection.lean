module

public import GLZ.BarnesSaddleRadial
public import GLZ.BarnesGammaProjection
public import GLZ.BarnesGeometry
public import GLZ.GammaRadialQuarterTail

/-! In the Barnes window the main ray has a uniformly positive Gamma
projection. The discarded low-radius range is bounded in mean units. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation GLZ.Binet GLZ.RationalIntervals

private theorem barnes_ray_parts {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hc : 3/10 ≤ h/betaClockNorm h) :
    let w := leftBetaRay h t
    0 < w.re ∧ 0 < w.im ∧ (3/10)*‖w‖ ≤ w.re := by
  have ρp := betaClockNorm_pos h
  dsimp only
  rw [(leftBetaRay_parts h t).1,(leftBetaRay_parts h t).2,norm_leftBetaRay ht.le]
  refine ⟨by positivity,by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right hc ht.le).trans_eq (by ring)

private theorem exp_three_point_one_ge : 21 ≤ Real.exp (31/10) := by
  have B := (expHornerBound_contains (q := 3) (by decide +kernel)).1
  have V : (20:ℚ) ≤ (expHornerBound 3).lower := by decide +kernel
  have H := (Rat.cast_le (K := ℝ)).mpr V
  push_cast at H B
  have E : 20 ≤ Real.exp 3 := H.trans B
  rw [show (31/10:ℝ) = 3+1/10 by norm_num,Real.exp_add]
  have Q := mul_le_mul E (Real.add_one_le_exp (1/10)) (by norm_num) (Real.exp_pos _).le
  linarith only [Q]

private theorem barnes_main_high_projection {a r m t : ℝ} (ha : 1 < a) (hr : 0 < r) (hr₂ : r ≤ a/2)
    (hh : 1 ≤ clock a r) (hm : 400 ≤ m) (hρ : betaClockNorm (clock a r) ≤ (201/100)*m)
    (ht : 3*m/(4*betaClockNorm (clock a r)) ≤ t) :
    1/60 ≤ (barnesMainRadialAmplitude a r t).re := by
  let h := clock a r
  let ρ := betaClockNorm h
  let Y := Real.sqrt (a*r)
  let A := barnesCurvature (1+a) Y
  let w := leftBetaRay h t
  let R := scaleStirling 1 a w
  let P := barnesPeriodic a w
  let G := barnesGaussianNormalized (1+a) Y w
  have mp : 0 < m := by linarith only [hm]
  have ap := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have hp := zero_lt_one.trans_le hh
  have ρp := betaClockNorm_pos h
  have tp : 0 < t := (show 0 < 3*m/(4*ρ) by positivity).trans_le ht
  obtain ⟨ρa,_,c,A₀,_⟩ := barnes_half_radius_bounds ha hr hr₂ hh
  obtain ⟨wr,wi,wc⟩ := barnes_ray_parts hp tp c
  have ar : (100/233:ℝ) ≤ a/ρ := by
    apply (le_div_iff₀ ρp).mpr
    linarith only [ρa]
  have mr : (100/201:ℝ) ≤ m/ρ := by
    apply (le_div_iff₀ ρp).mpr
    linarith only [hρ]
  have t₀ : (3/4)*(100/201:ℝ) ≤ t := by
    have q := mul_le_mul_of_nonneg_left mr (show (0:ℝ) ≤ 3/4 by norm_num)
    have e : (3/4:ℝ)*(m/ρ) = 3*m/(4*ρ) := by ring
    exact (q.trans_eq e).trans ht
  have W : ‖w‖ = t := norm_leftBetaRay tp.le
  have AW : ‖(A:ℂ)*w‖ = A*t := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (ap.le.trans A₀),W]
  have H : 128 ≤ ‖(A:ℂ)*w‖ := by
    rw [AW]
    have L : (3/4)*(100/233:ℝ)*m ≤ a*t := by
      calc
        _ ≤ (3/4)*(a/ρ)*m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ar (by norm_num)) mp.le
        _ = a*(3*m/(4*ρ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht ap.le
    have E := mul_le_mul_of_nonneg_right A₀ tp.le
    linarith only [E,L,hm]
  have GX : ‖G-1‖ ≤ 11/20 := barnesGaussianNormalized_error_high
    (by positivity : 0 ≤ 1+a) yp wr wc H
  have PX : ‖P-1‖ ≤ 1/10 := by
    apply barnesPeriodic_close_of_large_im ap wi
    apply exp_three_point_one_ge.trans
    apply Real.exp_le_exp.mpr
    have Y₀ : (3/4)*(100/233:ℝ)*(100/201) ≤ (a/ρ)*t := calc
      _ = (100/233)*((3/4)*(100/201)) := by ring
      _ ≤ _ := mul_le_mul ar t₀ (by positivity) (by positivity)
    have π₂ : (314/100:ℝ)^2 ≤ Real.pi^2 :=
      pow_le_pow_left₀ (by norm_num) (show (314/100:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_d2]) 2
    have e : 2*Real.pi*a*w.im = (2*Real.pi^2)*((a/ρ)*t) := by
      rw [show w.im = Real.pi*t/ρ from (leftBetaRay_parts h t).2]
      ring
    rw [e]
    have q := mul_le_mul (mul_le_mul_of_nonneg_left π₂ (show (0:ℝ) ≤ 2 by norm_num)) Y₀
      (by positivity) (by positivity)
    linarith only [q]
  have GN : ‖G‖ ≤ 31/20 := by
    have V := norm_add_le (G-1) 1
    rw [sub_add_cancel,norm_one] at V
    linarith only [V,GX]
  have E : ‖P*G-1‖ ≤ 141/200 := by
    rw [show P*G-1 = (P-1)*G+(G-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have V := mul_le_mul PX GN (norm_nonneg _) (by norm_num)
    linarith only [GX,V]
  obtain ⟨R₀,R₁,_⟩ := barnesGamma_bounds_on_ray ha.le hp tp c
  have q : ‖R*(P*G)-R‖ ≤ (141/200)*‖R‖ := by
    rw [show R*(P*G)-R = R*(P*G-1) by ring,norm_mul,mul_comm (141/200:ℝ)]
    exact mul_le_mul_of_nonneg_left E (norm_nonneg _)
  have j := (abs_le.mp ((abs_re_le_norm _).trans q)).1
  rw [sub_re] at j
  change 1/60 ≤ (R*P*G).re
  rw [mul_assoc]
  change (4/5)*‖R‖ ≤ R.re at R₀
  change 1/5 ≤ ‖R‖ at R₁
  linarith only [j,R₀,R₁]

private theorem barnes_main_low_projection {a r m t : ℝ} (ha : 1 < a) (hr : 0 < r) (hr₂ : r ≤ a/2)
    (hh : 1 ≤ clock a r) (hm : 400 ≤ m) (hρ : betaClockNorm (clock a r) ≤ (201/100)*m)
    (ht : t ∈ Ioc (0:ℝ) (3*m/(4*betaClockNorm (clock a r)))) :
    ‖barnesMainRadialAmplitude a r t‖ ≤ 300*(betaClockNorm (clock a r)*t/m)^(-2:ℝ) := by
  let h := clock a r
  let ρ := betaClockNorm h
  let Y := Real.sqrt (a*r)
  let A := barnesCurvature (1+a) Y
  let w := leftBetaRay h t
  let X := ρ*t/m
  let x := (Real.sqrt X)⁻¹
  have mp : 0 < m := by linarith only [hm]
  have ap := zero_lt_one.trans ha
  have yp : 0 < Y := Real.sqrt_pos.mpr (mul_pos ap hr)
  have hp := zero_lt_one.trans_le hh
  have ρp := betaClockNorm_pos h
  have tp : 0 < t := ht.1
  have Xp : 0 < X := by unfold X; positivity
  have xp : 0 < x := inv_pos.mpr (Real.sqrt_pos.mpr Xp)
  have X₁ : X ≤ 1 := by
    have Q := (le_div_iff₀ (show 0 < 4*ρ by positivity)).mp ht.2
    apply (div_le_one mp).mpr
    linarith only [Q,mp]
  have x₁ : 1 ≤ x := by
    have q := Real.sqrt_le_sqrt X₁
    rw [Real.sqrt_one] at q
    exact one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr Xp,q⟩
  obtain ⟨ρa,ρπ,c,A₀,_⟩ := barnes_half_radius_bounds ha hr hr₂ hh
  obtain ⟨wr,wi,wc⟩ := barnes_ray_parts hp tp c
  have W : ‖w‖ = t := norm_leftBetaRay tp.le
  have G := barnesGaussianNormalized_norm_le (by positivity : 0 ≤ 1+a) yp wr wc
  have R := (barnesGamma_bounds_on_ray ha.le hp tp c).2.2
  have q : X ≤ 4*t := by
    apply (div_le_iff₀ mp).mpr
    have Q := mul_le_mul_of_nonneg_right hρ tp.le
    nlinarith only [Q,mul_pos mp tp]
  have r : t^(-1/2:ℝ) ≤ 2*x := by
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg tp.le,← Real.sqrt_eq_rpow]
    have y : Real.sqrt X ≤ 2*Real.sqrt t := by
      have e := Real.sqrt_le_sqrt q
      have s₄ : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)]
      rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),s₄] at e
    unfold x
    have e := inv_anti₀ (Real.sqrt_pos.mpr Xp) y
    rw [mul_inv] at e
    norm_num at e
    linarith only [e]
  have R' : ‖scaleStirling 1 a w‖ ≤ 54*x := by
    change ‖scaleStirling 1 a w‖ ≤ 27*max 1 (t^(-1/2:ℝ)) at R
    apply R.trans
    have O : max 1 (t^(-1/2:ℝ)) ≤ 2*x := max_le (by linarith only [x₁]) r
    linarith only [mul_le_mul_of_nonneg_left O (show (0:ℝ) ≤ 27 by norm_num)]
  have ar : 100*ρ ≤ A*m := by
    have i := mul_le_mul_of_nonneg_left ρa (show (0:ℝ) ≤ 100 by norm_num)
    have j := mul_le_mul A₀ hm (by norm_num) (ap.le.trans A₀)
    change 100*ρ ≤ 100*((233/100)*a) at i
    change a*400 ≤ A*m at j
    linarith only [i,j,ap]
  have s : 100*X ≤ ‖(A:ℂ)*w‖ := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (ap.le.trans A₀),W]
    unfold X
    rw [← mul_div_assoc]
    apply (div_le_iff₀ mp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ar tp.le]
  have sr : 10*Real.sqrt X ≤ Real.sqrt ‖(A:ℂ)*w‖ := by
    have E := Real.sqrt_le_sqrt s
    have s₁₀ : Real.sqrt 100 = 10 := by
      rw [show (100:ℝ) = 10^2 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)]
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 100),s₁₀] at E
  have G' : ‖barnesGaussianNormalized (1+a) Y w‖ ≤ 3*x := by
    apply G.trans
    have Q := inv_anti₀ (mul_pos (by norm_num : (0:ℝ) < 10) (Real.sqrt_pos.mpr Xp)) sr
    rw [mul_inv] at Q
    change 1+20/(Real.sqrt ‖(A:ℂ)*w‖) ≤ 3*x
    rw [div_eq_mul_inv]
    change (Real.sqrt ‖(A:ℂ)*w‖)⁻¹ ≤ (10:ℝ)⁻¹*x at Q
    linarith only [Q,x₁]
  have P : ‖barnesPeriodic a w‖ ≤ 7/4 := by
    have b := barnesPeriodic_close ap wi
    rw [W,show w.im = Real.pi*t/ρ from (leftBetaRay_parts h t).2] at b
    have e : t/(a*(Real.pi*t/ρ)) = ρ/(Real.pi*a) := by
      field_simp [ap.ne',tp.ne',ρp.ne',Real.pi_ne_zero]
    rw [e] at b
    have j := (div_lt_iff₀ (mul_pos Real.pi_pos ap)).mpr ρπ
    have u := norm_add_le (barnesPeriodic a w-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at u
    linarith only [b,j,u]
  change ‖scaleStirling 1 a w*barnesPeriodic a w*barnesGaussianNormalized (1+a) Y w‖ ≤ 300*X^(-2:ℝ)
  rw [norm_mul,norm_mul]
  have K := mul_le_mul (mul_le_mul R' P (norm_nonneg _) (by positivity)) G' (norm_nonneg _) (by positivity)
  apply K.trans
  have e : X^(-2:ℝ) = x^4 := by
    rw [Real.rpow_neg Xp.le,Real.rpow_two]
    unfold x
    rw [inv_pow,show (4:ℕ) = 2*2 by norm_num,pow_mul,Real.sq_sqrt Xp.le]
  rw [e]
  have b := pow_le_pow_left₀ zero_le_one x₁ 2
  nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg x),sq_nonneg x]

theorem barnes_main_mass {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hr₂ : r ≤ a/2) (hh : 1 ≤ clock a r) (hρ : betaClockNorm (clock a r) ≤ (201/100)*shape N) :
    let ρ := betaClockNorm (clock a r)
    (1/100)*gammaRadialMass (shape N) ρ ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight (shape N) ρ t:ℂ)*barnesMainRadialAmplitude a r t).re := by
  let m := shape N
  let ρ := betaClockNorm (clock a r)
  have hN' : (400:ℝ) ≤ N := by exact_mod_cast hN
  have hm : 400 ≤ m := by unfold m shape; linarith only [hN']
  have ρp : 0 < ρ := betaClockNorm_pos _
  have i := (barnesMain_radial (by omega : 2 ≤ N) ha hr (zero_lt_one.trans_le hh)).1
  have A := gammaRadial_quarter_projection_lower hm ρp
    (show (0:ℝ) ≤ 1/60 by norm_num) (show (0:ℝ) ≤ 300 by norm_num) i
    (fun t ht => barnes_main_low_projection ha hr hr₂ hh hm hρ ht)
    (fun t ht => barnes_main_high_projection ha hr hr₂ hh hm hρ ht.le)
  have E : (193/200:ℝ)^m ≤ (1/2:ℝ)^(20:ℕ) := by
    calc
      _ ≤ (193/200:ℝ)^((400:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by exact_mod_cast hm)
      _ = ((193/200:ℝ)^(20:ℕ))^(20:ℕ) := by
        rw [Real.rpow_natCast,← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) 20
  have B := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ (1/60+300)*4 by norm_num)
  have C : (1/100:ℝ) ≤ 1/60-(1/60+300)*4*(193/200:ℝ)^m := by norm_num at B; linarith only [B]
  exact (mul_le_mul_of_nonneg_right C (gammaRadialMass_pos (by linarith only [hm]) ρp).le).trans A

end GLZ.WaveNodes
