module

public import GLZ.BetaRightRadial
public import GLZ.BetaRightLowProjection
public import GLZ.GammaRadialNorm
public import GLZ.GammaRadialQuarterTail
public import GLZ.BinetImaginary

/-! Apply the Gamma estimates to the right-window amplitudes. The coupled
bound retains the odd factor even after integrating across the low tail. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation GLZ.Binet

private theorem rightBeta_mass_parameters {N : ℕ} (hN : 400 ≤ N) {h : ℝ}
    (hh : h ∈ Icc (0:ℝ) 1) :
    let m := shape N
    let ρ := betaClockNorm (-h)
    400 ≤ m ∧ 0 < ρ ∧ ρ^2 ≤ (m-1)*(m-2) ∧ 60 ≤ m/(2*ρ) ∧ m/(2*ρ) ≤ m := by
  let m := shape N
  let ρ := betaClockNorm (-h)
  have M : 400 ≤ m := by
    unfold m shape
    have H : (400:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [H]
  have ρp : 0 < ρ := betaClockNorm_pos _
  have ρh : ρ ≤ 33/10 := betaClockNorm_right_le hh
  have ρl : 3 ≤ ρ := Real.pi_gt_three.le.trans (betaClockNorm_ge_pi (-h))
  have ml : (390:ℝ) ≤ m-1 := by linarith only [M]
  have mr : (390:ℝ) ≤ m-2 := by linarith only [M]
  have D := mul_le_mul ml mr (by norm_num) (by linarith only [M])
  have P := pow_le_pow_left₀ ρp.le ρh 2
  refine ⟨M,ρp,by nlinarith only [P,D],?_,?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 2*ρ)).mpr
    linarith only [M,ρh]
  · apply (div_le_iff₀ (by positivity : 0 < 2*ρ)).mpr
    exact le_mul_of_one_le_right (by linarith only [M]) (by linarith only [ρl])

private theorem rightBeta_lower_moment {N : ℕ} (hN : 400 ≤ N) {h d : ℝ}
    (hh : h ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d) {F : ℝ → ℂ}
    (iF : IntegrableOn (fun t => (gammaRadialWeight (shape N) (betaClockNorm (-h)) t:ℂ)*F t) (Ioi 0))
    (low : ∀ t, 0 < t → t ≤ shape N → ‖F t‖ ≤ 2000000*d*(shape N+1)*(1+t^(-2:ℝ)))
    (high : ∀ t, 60 ≤ t → d/10 ≤ (F t).re) :
    (9/100)*d*gammaRadialMass (shape N) (betaClockNorm (-h)) ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight (shape N) (betaClockNorm (-h)) t:ℂ)*F t).re := by
  let m := shape N
  let ρ := betaClockNorm (-h)
  let e := (7/8:ℝ)^m
  let C := 2000000*d*(m+1)
  obtain ⟨M,ρp,Q,T₀,T₁⟩ := rightBeta_mass_parameters hN hh
  have mp : 0 < m := by linarith only [M]
  have B := gammaRadial_half_projection_lower (show 2 < m by linarith only [M]) ρp Q
    (show 0 ≤ d/10 by positivity) (show 0 ≤ C by unfold C; positivity) iF
    (fun t ht => low t ht.1 (ht.2.trans T₁)) (fun t ht => high t (T₀.trans ht.le))
  have E : 50000*m^3*e ≤ 1/100 := (half_gamma_shape_numbers hN).2
  have p : 160000*m ≤ m^3 := by
    have s := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 400) M 2
    nlinarith only [mul_le_mul_of_nonneg_right s mp.le]
  have b : (1/10+2000000*(m+1))*5 ≤ 50000*m^3 := by linarith only [M,p]
  have e₀ : 0 ≤ e := by unfold e; positivity
  have D : (d/10+C)*5*e ≤ d/100 := by
    have h := (mul_le_mul_of_nonneg_right b e₀).trans E
    have H := mul_le_mul_of_nonneg_left h hd
    unfold C
    nlinarith only [H]
  exact (mul_le_mul_of_nonneg_right (by linarith only [D])
    (gammaRadialMass_pos mp ρp).le).trans B

private theorem rightBeta_shape_one_le {N : ℕ} (hN : 400 ≤ N) : 1 ≤ shape N := by
  unfold shape
  have b : (400:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [b]

theorem rightBeta_even_mass {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) :
    let m := shape N
    let ρ := betaClockNorm (-clock a r)
    (9/100)*gammaRadialMass m ρ ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*rightBetaProjectionAmplitude a r t 1).re := by
  have i := (rightBeta_coupled_radial (by omega : 2 ≤ N) ha ha₂ hr hc 1).1
  have hm := rightBeta_shape_one_le hN
  have H := rightBeta_lower_moment hN hc (show (0:ℝ) ≤ 1 by norm_num) i
    (fun t ht _ => by
      refine (norm_rightBeta_coupled_even_radial_le ha ha₂ hr hc ht).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity))
    (fun t ht => (rightBeta_coupled_positive_projection ha ha₂ hr hc ht).2)
  simpa only [mul_one] using H

theorem rightBeta_odd_mass {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) :
    let m := shape N
    let ρ := betaClockNorm (-clock a r)
    (9/100)*(a-1)*gammaRadialMass m ρ ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*rightBetaProjectionAmplitude a r t (-1)).re := by
  have i := (rightBeta_coupled_radial (by omega : 2 ≤ N) ha ha₂ hr hc (-1)).1
  have hm := rightBeta_shape_one_le hN
  exact rightBeta_lower_moment hN hc (sub_nonneg.mpr ha.le) i
    (fun t ht H => norm_rightBeta_coupled_odd_radial_le ha ha₂ hr hc ht hm H)
    (fun t ht => (rightBeta_coupled_positive_projection ha ha₂ hr hc ht).1)

noncomputable def rightBetaFastAmplitude (a r t : ℝ) : ℂ :=
  rightBetaFastNormalized a r t*rightBetaPeriodicDamping 1 (leftBetaRay (-clock a r) t)

theorem rightBeta_fast_mass {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1)
    (i : IntegrableOn (fun t => (gammaRadialWeight (shape N) (betaClockNorm (-clock a r)) t:ℂ)*
      rightBetaFastAmplitude a r t) (Ioi 0)) :
    (9/100)*gammaRadialMass (shape N) (betaClockNorm (-clock a r)) ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight (shape N) (betaClockNorm (-clock a r)) t:ℂ)*
        rightBetaFastAmplitude a r t).re := by
  have hm := rightBeta_shape_one_le hN
  have H := rightBeta_lower_moment hN hc (show (0:ℝ) ≤ 1 by norm_num) i
    (fun t ht _ => by
      refine (norm_rightBeta_fast_radial_le ha hr hc ht).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [hm]) (by positivity))
    (fun t ht => (show (1:ℝ)/10 ≤ 3/4 by norm_num).trans (rightBeta_fast_positive_projection ha hr hc ht))
  simpa only [mul_one] using H

private theorem rightBeta_imaginary_inverse_product {t : ℝ} (ht : 0 < t) :
    (1+(Real.sqrt t)⁻¹)^2*(1+t⁻¹) ≤ 4*(1+t^(-2:ℝ)) := by
  let x := (Real.sqrt t)⁻¹
  have x₂ : x^2 = t⁻¹ := by unfold x; rw [inv_pow,Real.sq_sqrt ht.le]
  have A : (1+x)^2 ≤ 2*(1+t⁻¹) := by nlinarith only [sq_nonneg (x-1),x₂]
  have B := mul_le_mul_of_nonneg_right A (show 0 ≤ 1+t⁻¹ by positivity)
  rw [Real.rpow_neg ht.le,Real.rpow_two,← inv_pow]
  nlinarith only [B,sq_nonneg (t⁻¹-1)]

private theorem norm_rightBetaSlowNormalized_imaginary {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaNormalizedAt a r (-1) a (I*(t:ℂ))‖ ≤ 10000*(1+t^(-2:ℝ)) := by
  let s := I*(t:ℂ)
  let B : ℝ := 1+a
  let ζ := (B:ℂ)*s
  have ap : 0 < a := zero_lt_one.trans_le ha
  have Bp : 0 < B := by unfold B; positivity
  have si : s.im = t := by simp [s,mul_im]
  have sr : s.re = 0 := by simp [s,mul_re]
  have sn : ‖s‖ = t := by simp [s,Real.norm_of_nonneg ht.le]
  have zi : ζ.im = B*t := by simp [ζ,mul_im,si]
  have zr : ζ.re = 0 := by simp [ζ,mul_re,sr]
  have zn : ‖ζ‖ = B*t := by simp [ζ,Real.norm_of_nonneg Bp.le,sn]
  have P : (2/5)*‖ζ‖ ≤ (ζ*rightBetaTimeDirection).re := by
    rw [zn,mul_re,zr,zi,rightBetaTimeDirection_parts.2,zero_mul,zero_sub]
    linarith only [mul_pos Bp ht]
  have M := norm_rightBetaCommonNormalized_le ha (rightBeta_parameter_mem ha hr hc)
    (si.symm ▸ ht) (by rw [sr,sn]; linarith only [ht]) P
  rw [sn] at M
  have Q : ‖Complex.exp (-rightBetaLog a s)‖ ≤ 1+(Real.sqrt t)⁻¹ := by
    have H := norm_scaleStirling_imaginary_le_sqrt_inv one_pos ap
      (show 1 ≤ 2*Real.pi*1 by linarith only [Real.pi_gt_three]) ht
    rw [scaleStirling_eq_exp_rationalBinet one_pos ap (si.symm ▸ ht),ofReal_one,one_mul] at H
    simpa only [rightBetaLog,neg_sub] using H
  have D : ‖rightBetaPeriodicDamping a s‖ ≤ 1+t⁻¹ := by
    have d := norm_rightBetaPeriodicDamping ap (si.symm ▸ ht)
    rw [si] at d
    have p : 1 ≤ 2*Real.pi*a := by
      have l := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*Real.pi by positivity)
      linarith only [l,Real.pi_gt_three]
    exact d.trans (add_le_add_right (inv_anti₀ ht (le_mul_of_one_le_left ht.le p)) 1)
  have E : rightBetaNormalizedAt a r (-1) a s =
      rightBetaCommonNormalized a r s*Complex.exp (-rightBetaLog a s)*rightBetaPeriodicDamping a s := by
    unfold rightBetaNormalizedAt rightBetaCommonNormalized
    simp only [ofReal_neg,ofReal_one,neg_one_mul,Complex.exp_add]
    ring
  rw [E,norm_mul,norm_mul]
  have h := mul_le_mul (mul_le_mul M Q (norm_nonneg _) (by positivity)) D (norm_nonneg _) (by positivity)
  apply h.trans
  have g := mul_le_mul_of_nonneg_left (rightBeta_imaginary_inverse_product ht) (show (0:ℝ) ≤ 2400 by norm_num)
  have p : 0 ≤ t^(-2:ℝ) := Real.rpow_nonneg ht.le _
  nlinarith only [g,p]

theorem rightBeta_slow_mass {N : ℕ} (hN : 400 ≤ N) {a r v : ℝ} (ha : 2 < a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) :
    let m := shape N
    let ρ := betaClockNorm (-clock a r)
    ‖∫ t in Ioi (0:ℝ), (gammaRadialWeight m (Real.pi*a) t:ℂ)*
      (Complex.exp (-(I*(v:ℂ))*(t:ℂ))*rightBetaNormalizedAt a r (-1) a (I*(t:ℂ)))‖ ≤
        (1/100)*gammaRadialMass m ρ := by
  let m := shape N
  let ρ := betaClockNorm (-clock a r)
  let σ := Real.pi*a
  let M := gammaRadialMass m ρ
  let e := (7/8:ℝ)^m
  have a₀ : 1 ≤ a := by linarith only [ha]
  obtain ⟨hm,ρp,hρ₂,_,_⟩ := rightBeta_mass_parameters hN hc
  change 400 ≤ m at hm
  have mp : 0 < m := by linarith only [hm]
  have m₂ : 2 < m := by linarith only [hm]
  have sp : 0 < σ := mul_pos Real.pi_pos (zero_lt_one.trans_le a₀)
  have d : ρ/σ ≤ 7/8 := by
    apply (div_le_iff₀ sp).mpr
    have h := mul_le_mul_of_nonneg_left ha.le Real.pi_pos.le
    have b := betaClockNorm_right_le hc
    unfold σ at *
    linarith only [h,b,Real.pi_gt_three]
  have q : 0 ≤ ρ/σ := div_nonneg ρp.le sp.le
  have M₀ := (gammaRadialMass_pos mp ρp).le
  have A := norm_gammaRadialIntegral_le m₂ sp (C := 10000)
    (F := fun t => Complex.exp (-(I*(v:ℂ))*(t:ℂ))*rightBetaNormalizedAt a r (-1) a (I*(t:ℂ)))
    (fun t ht => by
      rw [norm_mul,norm_exp]
      simp only [neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,
        sub_zero,neg_zero,Real.exp_zero,one_mul]
      exact norm_rightBetaSlowNormalized_imaginary a₀ hr hc ht)
  have E₁ : gammaRadialMass m σ ≤ e*M := by
    rw [gammaRadialMass_rate_change m ρp sp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow q d mp.le) M₀
  have j : 0 ≤ m-2 := (sub_pos.mpr m₂).le
  have e₀ : 0 ≤ e := by unfold e; positivity
  have Q : (ρ/σ)^(m-2) ≤ 2*e := by
    apply (Real.rpow_le_rpow q d j).trans
    rw [Real.rpow_sub (by norm_num : (0:ℝ) < 7/8),Real.rpow_two]
    change e/(7/8:ℝ)^2 ≤ 2*e
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [e₀])
  have D : gammaRadialMass (m-2) ρ ≤ M := by
    rw [gammaRadial_inverse_two_mass m₂ ρp]
    exact mul_le_of_le_one_right M₀
      ((div_le_one (mul_pos (by linarith only [hm]) (sub_pos.mpr m₂))).mpr hρ₂)
  have E₂ : gammaRadialMass (m-2) σ ≤ 2*e*M := by
    rw [gammaRadialMass_rate_change (m-2) ρp sp]
    exact mul_le_mul Q D (gammaRadialMass_pos (sub_pos.mpr m₂) ρp).le (by positivity)
  apply A.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add E₁ E₂) (by norm_num : (0:ℝ) ≤ 10000)).trans
  have H : 50000*m^3*e ≤ 1/100 := (half_gamma_shape_numbers hN).2
  have m₃ : 1 ≤ m^3 := one_le_pow₀ (by linarith only [hm])
  have L := mul_le_mul_of_nonneg_right (show (30000:ℝ) ≤ 50000*m^3 by linarith only [m₃]) e₀
  have S := mul_le_mul_of_nonneg_right (L.trans H) M₀
  change 10000*(e*M+2*e*M) ≤ (1/100)*M
  linarith only [S]

end GLZ.WaveNodes
