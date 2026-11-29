module

public import GLZ.BarnesSaddleRadial
public import GLZ.BarnesGeometry
public import GLZ.BinetImaginary
public import GLZ.BinetRationalScale
public import GLZ.GammaRadialNorm
public import GLZ.GammaRadialQuarterTail

/-! The slower imaginary branch has rate pi times a. Its correction
is exponentially smaller than the main Barnes mass in this window. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation GLZ.Binet

private theorem barnesBetaConstant_eq {b : ℝ} (hb : 0 < b) :
    2*Real.pi*Real.exp (betaConstantLog b) = Real.sqrt 2*Real.sqrt b := by
  have rad {x : ℝ} (hx : 0 < x) : Real.exp (Real.log x/2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
    congr 1
    ring
  have E : Real.exp (2*Real.log (Real.sqrt Real.pi)) = Real.pi := by
    rw [show 2*Real.log (Real.sqrt Real.pi) =
      Real.log (Real.sqrt Real.pi)+Real.log (Real.sqrt Real.pi) by ring,Real.exp_add,
      Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos),← pow_two,Real.sq_sqrt Real.pi_pos.le]
  rw [betaConstantLog,Real.exp_sub,Real.exp_sub,E,rad hb,rad (by norm_num : (0:ℝ) < 2)]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne']
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem oddDamping_full_rate {t : ℝ} (ht : 0 < t) :
    0 ≤ oddDamping t ∧ oddDamping t ≤ (1+t⁻¹)*Real.exp (-Real.pi*t) := by
  obtain ⟨p,D⟩ := oddDamping_majorant ht
  refine ⟨p,?_⟩
  apply (le_div_iff₀ (Real.exp_pos ((Real.pi/2)*t))).mpr at D
  rwa [mul_div_assoc,← Real.exp_sub,show -(Real.pi/2)*t-Real.pi/2*t = -Real.pi*t by ring] at D

private theorem barnesSlowCoefficient_le {a r t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) :
    ‖closedCenteredCoeff a⁻¹ r (I*((a*t:ℝ):ℂ))‖ ≤ Real.pi*(1+(Real.sqrt t)⁻¹)^2 := by
  let s := I*(t:ℂ)
  let u := I*((a*t:ℝ):ℂ)
  let v := I*(((1+a)*t:ℝ):ℂ)
  have ap := zero_lt_one.trans_le ha
  have up : 0 < u.im := by simpa [u,mul_im] using mul_pos ap ht
  have sp : 0 < s.im := by simpa [s,mul_im] using ht
  have p : (↑(a⁻¹):ℂ)*u = s := by
    unfold u s
    push_cast
    field_simp [ofReal_ne_zero.mpr ap.ne']
  have l : ((↑(a⁻¹):ℂ)+1)*u = v := by
    rw [add_mul,p,one_mul]
    unfold s u v
    push_cast
    ring
  have R : scaleStirling a⁻¹ 1 u = scaleStirling 1 a s := by
    rw [scaleStirling_eq_exp_rationalBinet (inv_pos.mpr ap) one_pos up,
      scaleStirling_eq_exp_rationalBinet one_pos ap sp,ofReal_one,one_mul,one_mul,p]
    congr 2
    unfold u s
    push_cast
    ring
  have K := norm_scaleStirling_imaginary_le_sqrt_inv one_pos ap
    (show 1 ≤ 2*Real.pi*1 by linarith only [Real.pi_gt_three]) ht
  have V := norm_scaleStirling_imaginary_le_sqrt_inv one_pos (by norm_num : (0:ℝ) < 2)
    (show 1 ≤ 2*Real.pi*1 by linarith only [Real.pi_gt_three])
    (show 0 < (1+a)*t by positivity)
  have vv : ‖scaleStirling 1 2 v‖ ≤ 1+(Real.sqrt t)⁻¹ :=
    V.trans (add_le_add_right (inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt
      (le_mul_of_one_le_left ht.le (by linarith only [ha])))) 1)
  have G := norm_centeredBeta_le (betaParameter a⁻¹ r) (u := v) (by simp [v,mul_re])
  unfold closedCenteredCoeff
  rw [R,l,norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul K vv (norm_nonneg _) (by positivity)) G (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private theorem barnes_slow_inverse_product {t : ℝ} (ht : 0 < t) :
    (1+(Real.sqrt t)⁻¹)^2*(1+t⁻¹) ≤ 4*(1+t^(-2:ℝ)) := by
  let x := (Real.sqrt t)⁻¹
  have x₂ : x^2 = t⁻¹ := by unfold x; rw [inv_pow,Real.sq_sqrt ht.le]
  have P : (1+x)^2 ≤ 2*(1+t⁻¹) := by nlinarith only [sq_nonneg (x-1),x₂]
  have Q := mul_le_mul_of_nonneg_right P (show 0 ≤ 1+t⁻¹ by positivity)
  rw [Real.rpow_neg ht.le,Real.rpow_two,← inv_pow]
  nlinarith only [Q,sq_nonneg (t⁻¹-1)]

private theorem norm_barnesSlowCorrection_pointwise {N : ℕ} {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (ht : 0 < t) :
    ‖barnesSlowCorrectionDensity N a r t‖ ≤
      (8*Real.pi*Real.sqrt a)*t^N*Real.exp (-(Real.pi*a)*t)*(1+t^(-2:ℝ)) := by
  let u := a*t
  let b := a⁻¹
  let C := 2*Real.pi*Real.exp (betaConstantLog b)
  let S := closedCenteredCoeff b r (I*(u:ℂ))
  have ap := zero_lt_one.trans_le ha
  have bp := inv_pos.mpr ap
  have up : 0 < u := mul_pos ap ht
  have Ca : a*C ≤ 2*Real.sqrt a := by
    have e : a*Real.sqrt b = Real.sqrt a := by
      rw [show b = a⁻¹ from rfl,Real.sqrt_inv,← div_eq_mul_inv]
      apply (div_eq_iff (Real.sqrt_pos.mpr ap).ne').mpr
      rw [← pow_two,Real.sq_sqrt ap.le]
    rw [show C = Real.sqrt 2*Real.sqrt b from barnesBetaConstant_eq bp,mul_left_comm,e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  obtain ⟨D₀,D⟩ := oddDamping_full_rate up
  have D₁ : oddDamping u ≤ (1+t⁻¹)*Real.exp (-Real.pi*u) :=
    D.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (inv_anti₀ ht (le_mul_of_one_le_left ht.le ha)) 1) (Real.exp_pos _).le)
  have H := norm_barnesSlowCorrectionDensity_le (N := N) (a := a) (r := r) ht
  refine H.trans ?_
  have E : ‖barnesSlowScaledDensity N a r t‖ = a*C*t^N*‖S‖*oddDamping u := by
    rw [barnesSlowScaledDensity_eq N ap hr,barnesImaginaryDensity_eq bp hr up,imaginaryBetaMode]
    have n : ‖Complex.exp (I*((clock b r*u:ℝ):ℂ))‖ = 1 := by simp [norm_exp,mul_re]
    simp only [norm_mul,norm_inv,norm_pow,norm_I,one_pow,norm_real,Real.norm_of_nonneg ap.le,
      Real.norm_of_nonneg up.le,Real.norm_of_nonneg D₀,Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (Real.exp_pos (betaConstantLog a⁻¹)).le,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    change (a^N)⁻¹*(a*(C*1*(u^N*‖Complex.exp (I*((clock b r*u:ℝ):ℂ))‖*‖S‖*oddDamping u))) = _
    rw [n,show u^N = a^N*t^N by unfold u; rw [mul_pow]]
    field_simp [(pow_pos ap N).ne']
  rw [E]
  have S₀ := barnesSlowCoefficient_le (r := r) ha ht
  calc
    _ ≤ ((2*Real.sqrt a)*t^N)*(Real.pi*(1+(Real.sqrt t)⁻¹)^2)*
        ((1+t⁻¹)*Real.exp (-Real.pi*u)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right Ca (pow_nonneg ht.le N)) S₀
        (norm_nonneg _) (by positivity)) D₁ D₀ (by positivity)
    _ = ((2*Real.sqrt a)*t^N*Real.pi*Real.exp (-Real.pi*u))*
        ((1+(Real.sqrt t)⁻¹)^2*(1+t⁻¹)) := by ring
    _ ≤ ((2*Real.sqrt a)*t^N*Real.pi*Real.exp (-Real.pi*u))*(4*(1+t^(-2:ℝ))) :=
      mul_le_mul_of_nonneg_left (barnes_slow_inverse_product ht) (by positivity)
    _ = _ := by rw [show -Real.pi*u = -(Real.pi*a)*t by unfold u; ring]; ring

private theorem barnesSlow_gamma_envelope {N : ℕ} {a r t : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hr₂ : r ≤ a/2) (hh : 1 ≤ clock a r) (ht : 0 < t) :
    ‖barnesSlowCorrectionDensity N a r t‖ ≤ (64*barnesMainRadialConstant a r)*
      (gammaRadialWeight (shape N) ((7/8)*(Real.pi*a)) t*(1+t^(-2:ℝ))) := by
  let A := barnesCurvature (1+a) (Real.sqrt (a*r))
  let C := barnesMainRadialConstant a r
  let σ := Real.pi*a
  let m := shape N
  have ap := zero_lt_one.trans ha
  have Ap : 0 < A := by unfold A barnesCurvature; positivity
  have σp : 0 < σ := mul_pos Real.pi_pos ap
  have Ac := (barnes_half_radius_bounds ha hr hr₂ hh).2.2.2.2
  have C' : C*Real.sqrt A = Real.sqrt a*Real.sqrt (2*Real.pi) := by
    unfold C barnesMainRadialConstant
    change Real.sqrt a*Real.sqrt (2*Real.pi)*A^(-(1/2):ℝ)*Real.sqrt A = _
    rw [mul_assoc,Real.sqrt_eq_rpow A,← Real.rpow_add Ap,show -(1/2:ℝ)+1/2 = 0 by norm_num,
      Real.rpow_zero,mul_one]
  have H : Real.pi*Real.sqrt t*Real.sqrt A ≤ Real.sqrt (2*Real.pi)*(1+σ*t) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt Ap.le,
      Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
    have q := mul_le_mul_of_nonneg_right Ac (show 0 ≤ Real.pi*t by positivity)
    have y : 0 < Real.pi*a*t := mul_pos σp ht
    have b : Real.pi*t*A ≤ 2*(1+σ*t)^2 := by
      unfold σ
      change A*(Real.pi*t) ≤ 3*a*(Real.pi*t) at q
      nlinarith only [q,sq_nonneg (1-Real.pi*a*t),y]
    have e := mul_le_mul_of_nonneg_left b Real.pi_pos.le
    linarith only [e]
  have K : Real.pi*Real.sqrt a*Real.sqrt t ≤ C*(1+σ*t) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr Ap)
    have J := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg a)
    calc
      _ = Real.sqrt a*(Real.pi*Real.sqrt t*Real.sqrt A) := by ring
      _ ≤ _ := J
      _ = (Real.sqrt a*Real.sqrt (2*Real.pi))*(1+σ*t) := by ring
      _ = _ := by rw [← C']; ring
  have T : t^N = t^(m-1)*Real.sqrt t := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,← Real.rpow_natCast]
    congr 1
    unfold m shape
    ring
  have D : (1+σ*t)*Real.exp (-σ*t) ≤ 8*Real.exp (-((7/8)*σ)*t) := by
    have v := Real.add_one_le_exp (σ*t/8)
    have p : 1+σ*t ≤ 8*Real.exp (σ*t/8) := by linarith only [v]
    refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  apply (norm_barnesSlowCorrection_pointwise ha.le hr ht).trans
  change (8*Real.pi*Real.sqrt a)*t^N*Real.exp (-σ*t)*(1+t^(-2:ℝ)) ≤ _
  rw [T]
  unfold gammaRadialWeight
  calc
    _ = (Real.pi*Real.sqrt a*Real.sqrt t)*(8*t^(m-1)*Real.exp (-σ*t)*(1+t^(-2:ℝ))) := by ring
    _ ≤ (C*(1+σ*t))*(8*t^(m-1)*Real.exp (-σ*t)*(1+t^(-2:ℝ))) :=
      mul_le_mul_of_nonneg_right K (by positivity)
    _ = ((1+σ*t)*Real.exp (-σ*t))*(8*C*t^(m-1)*(1+t^(-2:ℝ))) := by ring
    _ ≤ (8*Real.exp (-((7/8)*σ)*t))*(8*C*t^(m-1)*(1+t^(-2:ℝ))) :=
      mul_le_mul_of_nonneg_right D (by have h := barnesMainRadialConstant_pos ap hr; positivity)
    _ = _ := by ring

theorem barnes_slow_correction_small {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a)
    (hr : 0 < r) (hr₂ : r ≤ a/2) (hh : 1 ≤ clock a r)
    (hρ : betaClockNorm (clock a r) ≤ (201/100)*shape N) :
    ‖∫ t in Ioi (0:ℝ), barnesSlowCorrectionDensity N a r t‖ ≤
      (1/1000)*barnesMainRadialConstant a r*gammaRadialMass (shape N) (betaClockNorm (clock a r)) := by
  let m := shape N
  let ρ := betaClockNorm (clock a r)
  let σ := (7/8)*(Real.pi*a)
  let C := barnesMainRadialConstant a r
  let M := gammaRadialMass m ρ
  let q := (7/8:ℝ)^m
  have ap := zero_lt_one.trans ha
  have Cp : 0 < C := barnesMainRadialConstant_pos ap hr
  have ρp : 0 < ρ := betaClockNorm_pos _
  have σp : 0 < σ := by unfold σ; positivity
  have n : (400:ℝ) ≤ N := by exact_mod_cast hN
  have hm : 400 ≤ m := by unfold m shape; linarith only [n]
  have mp : 0 < m := by linarith only [hm]
  have m₂ : 2 < m := by linarith only [hm]
  have Mp := gammaRadialMass_pos mp ρp
  have d : ρ/σ ≤ 7/8 := by
    have P := (barnes_half_radius_bounds ha hr hr₂ hh).2.1
    apply (div_le_iff₀ σp).mpr
    unfold σ
    nlinarith only [P,mul_pos Real.pi_pos ap]
  have d₀ : 0 ≤ ρ/σ := div_nonneg ρp.le σp.le
  have B : gammaRadialMass m σ ≤ q*M := by
    rw [gammaRadialMass_rate_change m ρp σp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow d₀ d mp.le) Mp.le
  have D : ρ^2/((m-1)*(m-2)) ≤ 5 := by
    apply (div_le_iff₀ (mul_pos (by linarith only [hm]) (sub_pos.mpr m₂))).mpr
    have P := pow_le_pow_left₀ ρp.le hρ 2
    change ρ^2 ≤ ((201/100)*m)^2 at P
    nlinarith only [P,mp.le,mul_nonneg mp.le (show 0 ≤ m-100 by linarith only [hm])]
  have E : gammaRadialMass (m-2) ρ ≤ 5*M := by
    rw [gammaRadial_inverse_two_mass m₂ ρp,mul_comm 5]
    exact mul_le_mul_of_nonneg_left D Mp.le
  have F : gammaRadialMass (m-2) σ ≤ 10*q*M := by
    have Q : (ρ/σ)^(m-2) ≤ 2*q := by
      apply (Real.rpow_le_rpow d₀ d (sub_pos.mpr m₂).le).trans
      rw [Real.rpow_sub (by norm_num : (0:ℝ) < 7/8),Real.rpow_two]
      have h : 0 ≤ q := by unfold q; positivity
      exact (div_le_iff₀ (by norm_num)).mpr (by nlinarith only [h])
    rw [gammaRadialMass_rate_change (m-2) ρp σp]
    exact (mul_le_mul Q E (gammaRadialMass_pos (sub_pos.mpr m₂) ρp).le (by unfold q; positivity)).trans_eq
      (by ring)
  have L := norm_integral_le_gammaRadial_envelope m₂ σp
    (fun t ht => barnesSlow_gamma_envelope (N := N) ha hr hr₂ hh ht)
  apply L.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add B F) (show 0 ≤ 64*C by positivity)).trans
  have small : 50000*m^3*q ≤ 1/100 := (half_gamma_shape_numbers hN).2
  have p : 1 ≤ m^3 := one_le_pow₀ (show 1 ≤ m by linarith only [hm])
  have Q := mul_le_mul_of_nonneg_right (show (7040:ℝ) ≤ 50000*m^3 by linarith only [p])
    (show 0 ≤ q by unfold q; positivity)
  have V : 704*q ≤ 1/1000 := by linarith only [Q.trans small]
  have U := mul_le_mul_of_nonneg_right V (mul_pos Cp Mp).le
  change 64*C*(q*M+10*q*M) ≤ (1/1000)*C*M
  nlinarith only [U]

end GLZ.WaveNodes
