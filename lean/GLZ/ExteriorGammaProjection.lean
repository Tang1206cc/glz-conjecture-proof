module

public import GLZ.ExteriorPairFactor
public import GLZ.GammaRadialTwoThirds
public import GLZ.BarnesRotatedGaussian

/-! The exterior Gamma average has a strictly positive real part.
The lower projection is integrated against the exact first moment. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set Filter MeasureTheory GLZ.WaveNodes GLZ.NegativeClock GLZ.Binet
  GLZ.PositivePhase GLZ.GammaExpectation

private theorem exterior_gamma_ratio_relative {a κ t t₀ : ℝ} (ha : 1 < a) (hk : 0 < κ)
    (hh : 0 < clock a (a/κ^2)) (ht : 0 < t) (ht₀ : 0 < t₀) :
    let w (r : ℝ) := leftBetaRay (clock a (a/κ^2)) r
    let R (r : ℝ) := ‖Complex.exp (exteriorPairLog a κ (w r))‖
    let U := t/t₀
    min U U⁻¹*R t₀ ≤ R t ∧ R t ≤ max U U⁻¹*R t₀ := by
  let w (r : ℝ) := leftBetaRay (clock a (a/κ^2)) r
  let L (r : ℝ) := exteriorPairLog a κ (w r)
  let R (r : ℝ) := ‖Complex.exp (L r)‖
  let U := t/t₀
  have up : 0 < U := div_pos ht ht₀
  have δ : exteriorFastAngle a κ ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨Real.arctan_pos.mpr (div_pos Real.pi_pos hh),Real.arctan_lt_pi_div_two _⟩
  have B : ‖L t-L t₀‖ ≤ |Real.log U| := by
    have H := angularScaleLog_logRadius_lipschitz (a := κ*a⁻¹) (b := κ) (by positivity) hk δ
      (Real.log t) (Real.log t₀)
    rw [Real.exp_log ht,Real.exp_log ht₀,← exteriorPairLog_eq_angular hh ht,
      ← exteriorPairLog_eq_angular hh ht₀,← Real.log_div ht.ne' ht₀.ne'] at H
    exact H
  have P := abs_le.mp ((abs_re_le_norm _).trans B)
  rw [sub_re] at P
  have Ep : Real.exp (Real.log U) = U := Real.exp_log up
  have En : Real.exp (-Real.log U) = U⁻¹ := by rw [Real.exp_neg,Ep]
  have Q : Real.exp (-|Real.log U|) = min U U⁻¹ ∧ Real.exp |Real.log U| = max U U⁻¹ := by
    rcases le_or_gt 1 U with u|u
    · have l := Real.log_nonneg u
      have a : U⁻¹ ≤ U := (inv_le_one_of_one_le₀ u).trans u
      rw [abs_of_nonneg l,Ep,En,min_eq_right a,max_eq_left a]
      exact ⟨rfl,rfl⟩
    · have l := Real.log_nonpos up.le u.le
      have a : U ≤ U⁻¹ := u.le.trans ((one_le_inv₀ up).mpr u.le)
      rw [abs_of_nonpos l,neg_neg,Ep,En,min_eq_left a,max_eq_right a]
      exact ⟨rfl,rfl⟩
  change min U U⁻¹*R t₀ ≤ R t ∧ R t ≤ max U U⁻¹*R t₀
  rw [← Q.1,← Q.2]
  unfold R
  rw [norm_exp,norm_exp,← Real.exp_add,← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith only [P.1]),Real.exp_le_exp.mpr (by linarith only [P.2])⟩

private theorem min_inv_affine_lower {u : ℝ} (hu : 2/3 ≤ u) :
    (2/3)*(1-u/4) ≤ min u u⁻¹ := by
  have up : 0 < u := by linarith only [hu]
  apply le_min (by linarith only [hu])
  rw [← one_div]
  apply (le_div_iff₀ up).mpr
  nlinarith only [sq_nonneg (u-2)]

private theorem exterior_ray_scaled {h t : ℝ} :
    leftBetaRay h 1*(t:ℂ) = leftBetaRay h t := by
  unfold leftBetaRay
  push_cast
  ring

theorem exterior_gamma_projection {N : ℕ} (hN : 400 ≤ N) {a κ : ℝ}
    (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2) (hh : 1 ≤ clock a (a/κ^2))
    {ε : ℂ} (he : ε = 1 ∨ ε = -1)
    (iF : let h := clock a (a/κ^2)
          let ρ := (κ*a⁻¹)*betaClockNorm h
          let z := leftBetaRay h 1
          IntegrableOn (fun t => (gammaRadialWeight (shape N) ρ t:ℂ)*
            exteriorPairAmplitude (a-1) (1-a⁻¹) (κ/(a-1)) z t ε) (Ioi 0)) :
    let h := clock a (a/κ^2)
    let ρ := (κ*a⁻¹)*betaClockNorm h
    let z := leftBetaRay h 1
    0 < (∫ t in Ioi (0:ℝ), (gammaRadialWeight (shape N) ρ t:ℂ)*
      exteriorPairAmplitude (a-1) (1-a⁻¹) (κ/(a-1)) z t ε).re := by
  let m := shape N
  let h := clock a (a/κ^2)
  let ρ := (κ*a⁻¹)*betaClockNorm h
  let z := leftBetaRay h 1
  let w (t : ℝ) := leftBetaRay h t
  let K := κ*(1+a⁻¹)
  let A := barnesCurvature K 1
  let q := exteriorParityScale a ε
  let t₀ := m/ρ
  let R (t : ℝ) := ‖Complex.exp (exteriorPairLog a κ (w t))‖
  let U (t : ℝ) := ρ*t/m
  let G (t : ℝ) := exteriorPairAmplitude (a-1) (1-a⁻¹) (κ/(a-1)) z t ε
  let M (t : ℝ) := 1+ε*Complex.exp (-(exteriorPairExponent a κ (w t)))
  let F (t : ℝ) := Complex.exp (exteriorPairLog a κ (w t))*M t
  let J (t : ℝ) := barnesGaussianNormalized K 1 (w t)
  let s := q*R t₀
  let D₀ := (1/400000)*s
  let C₀ := 300*(m+1)*s
  have hm : 400 ≤ m := by
    have H : (400:ℝ) ≤ N := by exact_mod_cast hN
    unfold m shape
    linarith only [H]
  have mp : 0 < m := by linarith only [hm]
  have hp : 0 < h := zero_lt_one.trans_le hh
  have zp : 0 < z.re := leftBetaRay_re_pos hp (by norm_num)
  have rp : 0 < ρ := by unfold ρ; exact mul_pos (by positivity) (betaClockNorm_pos h)
  have Kp : 0 < K := by unfold K; positivity
  have Ap : 0 < A := by unfold A barnesCurvature; positivity
  have tp : 0 < t₀ := div_pos mp rp
  have qp : 0 < q := exteriorParityScale_pos ha ε
  have Rpos (t : ℝ) : 0 < R t := by unfold R; rw [norm_exp]; exact Real.exp_pos _
  have sp : 0 < s := mul_pos qp (Rpos _)
  have C₀p : 0 ≤ C₀ := by unfold C₀; positivity
  have D₀p : 0 ≤ D₀ := by unfold D₀; positivity
  have E (t : ℝ) (ht : 0 < t) : G t = J t*F t := by
    have x := exterior_pair_amplitude_eq ha hk zp ht ε
    dsimp only at x
    rw [show z*(t:ℂ) = w t from exterior_ray_scaled] at x
    exact x
  have aU (t : ℝ) (ht : 0 < t) : 250*U t ≤ A*t := by
    have e := mul_le_mul_of_nonneg_right (exterior_rate_le_curvature ha hk hk₂ hh) ht.le
    change ρ*t ≤ (8/5)*A*t at e
    have eu : ρ*t = m*U t := by unfold U; field_simp [mp.ne']
    rw [eu] at e
    have p : 0 ≤ U t := div_nonneg (mul_nonneg rp.le ht.le) mp.le
    have f := mul_le_mul_of_nonneg_right hm p
    linarith only [e,f]
  have Rbound (t : ℝ) (ht : 0 < t) :
      min (U t) (U t)⁻¹*R t₀ ≤ R t ∧ R t ≤ max (U t) (U t)⁻¹*R t₀ := by
    have e : t/t₀ = U t := by unfold t₀ U; field_simp [mp.ne',rp.ne']
    have H := exterior_gamma_ratio_relative ha hk hp ht tp
    change min (t/t₀) (t/t₀)⁻¹*R t₀ ≤ R t ∧ R t ≤ max (t/t₀) (t/t₀)⁻¹*R t₀ at H
    rwa [e] at H
  have zr (t : ℝ) (ht : 0 < t) : ‖(A:ℂ)*w t‖ = A*t := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg Ap.le,norm_leftBetaRay ht.le]
  have hi (t : ℝ) (ht : t ∈ Ioi ((2/3)*m/ρ)) : D₀*(1-U t/4) ≤ (G t).re := by
    have tt : 0 < t := (show 0 < (2/3:ℝ)*m/ρ by positivity).trans ht
    have uh : 2/3 ≤ U t := by
      have H := (div_le_iff₀ rp).mp ht.le
      exact (le_div_iff₀ mp).mpr (by linarith only [H])
    have Z : 160 ≤ ‖(A:ℂ)*w t‖ := by rw [zr t tt]; linarith only [aU t tt,uh]
    have G₀ := barnesGaussianNormalized_error_rotated Kp.le (leftBetaRay_re_pos hp tt) (leftBetaRay_cos_lower hh tt) Z
    change ‖J t-1‖ ≤ 1/50 at G₀
    have f := exterior_pair_factor_size ha hk hk₂ hh tt he
    change (1/25)*‖F t‖ ≤ (F t).re ∧ q/4000 ≤ ‖M t‖ at f
    have g : (1/50)*‖F t‖ ≤ (G t).re := by
      rw [E t tt]
      have n : ‖J t*F t-F t‖ ≤ (1/50)*‖F t‖ := by
        rw [show J t*F t-F t = (J t-1)*F t by ring,norm_mul]
        exact mul_le_mul_of_nonneg_right G₀ (norm_nonneg _)
      have e := (abs_le.mp ((abs_re_le_norm _).trans n)).1
      rw [sub_re] at e
      linarith only [f.1,e]
    have n : ‖F t‖ = R t*‖M t‖ := norm_mul _ _
    have r := mul_le_mul_of_nonneg_left f.2 (Rpos t).le
    have l := (mul_le_mul_of_nonneg_right (min_inv_affine_lower uh) (Rpos t₀).le).trans (Rbound t tt).1
    have p := mul_le_mul_of_nonneg_right l (div_nonneg qp.le (by norm_num : (0:ℝ) ≤ 200000))
    have h₁ : (q/200000)*R t ≤ (G t).re := by
      rw [n] at g
      linarith only [g,r]
    by_cases u : 1-U t/4 ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos D₀p u).trans ((mul_nonneg (by norm_num) (norm_nonneg _)).trans g)
    · have h₂ : D₀*(1-U t/4) ≤ ((2/3)*(1-U t/4)*R t₀)*(q/200000) := by
        unfold D₀ s
        have B : 0 ≤ (1-U t/4)*(q*R t₀) := mul_nonneg (le_of_not_ge u) sp.le
        nlinarith only [B]
      exact h₂.trans (p.trans (by simpa only [mul_comm (R t)] using h₁))
  have lo (t : ℝ) (ht : t ∈ Ioc (0:ℝ) ((2/3)*m/ρ)) : ‖G t‖ ≤ C₀*(U t)^(-2:ℝ) := by
    have tt : 0 < t := ht.1
    have up : 0 < U t := div_pos (mul_pos rp tt) mp
    have u₁ : U t ≤ 1 := by
      have H := (le_div_iff₀ rp).mp ht.2
      exact (div_le_one mp).mpr (by linarith only [H,mp])
    have uinv : 1 ≤ (U t)⁻¹ := (one_le_inv₀ up).mpr u₁
    have Rb := (Rbound t tt).2
    rw [max_eq_right (u₁.trans uinv)] at Rb
    have Jb := barnesGaussianNormalized_norm_le Kp.le one_pos (leftBetaRay_re_pos hp tt) (leftBetaRay_cos_lower hh tt)
    rw [show ‖(barnesCurvature K 1:ℂ)*w t‖ = A*t from zr t tt] at Jb
    have H : 10*U t ≤ Real.sqrt (A*t) := by
      apply (Real.le_sqrt (by positivity) (mul_nonneg Ap.le tt.le)).mpr
      have P := mul_le_mul_of_nonneg_right u₁ up.le
      nlinarith only [P,aU t tt,up]
    have j : ‖J t‖ ≤ 3/(U t) := by
      have p := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 20 by norm_num) (show 0 < 10*U t by positivity) H
      have P : 20/(10*U t) = 2/(U t) := by field_simp [up.ne']; ring
      rw [P] at p
      have Q : 2/(U t) ≤ 3/(U t)-1 := by
        apply le_sub_iff_add_le.mpr
        rw [← div_self up.ne',← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [u₁]) up.le
      linarith only [Jb,p,Q]
    have Mb := exterior_pair_factor_low ha hk hk₂ hh tt mp (ρ := ρ) rfl u₁ he
    change ‖M t‖ ≤ 16*(m+1)*q at Mb
    rw [E t tt,norm_mul,show ‖F t‖ = R t*‖M t‖ from norm_mul _ _]
    have H₁ : 0 ≤ (U t)⁻¹*R t₀ := by positivity
    have H₂ : 0 ≤ 16*(m+1)*q := by positivity
    apply (mul_le_mul j (mul_le_mul Rb Mb (norm_nonneg _) H₁) (by positivity) (by positivity)).trans
    rw [Real.rpow_neg up.le,Real.rpow_two]
    have X : 0 ≤ (m+1)*s*((U t)^2)⁻¹ := by positivity
    unfold s at X
    unfold C₀ s
    simp only [div_eq_mul_inv,← inv_pow] at X ⊢
    nlinarith only [X]
  have P := gammaRadial_two_thirds_affine_projection hm rp D₀p C₀p iF lo hi
  apply lt_of_lt_of_le _ P
  apply mul_pos _ (gammaRadialMass_pos mp rp)
  have Cb : C₀+D₀ ≤ 301*(m+1)*s := by
    unfold C₀ D₀
    nlinarith only [sp,mul_nonneg mp.le sp.le]
  have V : 0 ≤ 5*(931/1000:ℝ)^m := by positivity
  have Q := mul_le_mul_of_nonneg_right Cb V
  have S := mul_lt_mul_of_pos_right (gammaRadial_two_thirds_tail_coefficient hN) sp
  rw [show (N:ℝ)+3/2 = m+1 by unfold m shape; ring] at S
  change 5*301*(m+1)*(931/1000:ℝ)^m*s < (1/1000000)*s at S
  have E : D₀ = (1/400000)*s := rfl
  nlinarith only [Q,S,sp,E]

end GLZ.ExteriorGamma
