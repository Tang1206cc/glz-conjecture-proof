module

public import GLZ.ExteriorRayGeometry
public import GLZ.BinetScaleSector
public import GLZ.BetaLeftAmplitudeBounds

/-! The Gamma ratio and the exponential interference factor preserve
a positive projection, with a uniform odd-parity normalization. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set GLZ.Binet GLZ.WaveNodes GLZ.NegativeClock GLZ.PositivePhase

noncomputable def exteriorPairLog (a κ : ℝ) (w : ℂ) : ℂ :=
  scaleMomentDifference (κ*a⁻¹) κ w

noncomputable def exteriorPairExponent (a κ : ℝ) (w : ℂ) : ℂ :=
  exteriorGapRate a κ*w+2*exteriorPairLog a κ w

noncomputable def exteriorParityScale (a : ℝ) (ε : ℂ) : ℝ :=
  if ε = 1 then 1 else 1-a⁻¹

theorem exteriorParityScale_pos {a : ℝ} (ha : 1 < a) (ε : ℂ) : 0 < exteriorParityScale a ε := by
  unfold exteriorParityScale
  split
  · exact zero_lt_one
  · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)

theorem exterior_pair_amplitude_eq {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ)
    {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) (ε : ℂ) :
    let w := z*(t:ℂ)
    exteriorPairAmplitude (a-1) (1-a⁻¹) (κ/(a-1)) z t ε =
      barnesGaussianNormalized (κ*(1+a⁻¹)) 1 w*
        (Complex.exp (exteriorPairLog a κ w)*(1+ε*Complex.exp (-(exteriorPairExponent a κ w)))) := by
  let A := a-1
  let B := 1-a⁻¹
  let b := κ/A
  let w := z*(t:ℂ)
  let L := exteriorPairLog a κ w
  let X := exteriorPairExponent a κ w
  let D := exteriorGapRate a κ
  have ap := zero_lt_one.trans ha
  have Ap : 0 < A := sub_pos.mpr ha
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have bp : 0 < b := div_pos hk Ap
  have wp : 0 < w.re := by
    simpa only [w,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] using mul_pos hz ht
  have p : 0 < ((b:ℂ)*w).re := by
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos bp wp
  have BB : B = A*a⁻¹ := by unfold B A; rw [sub_mul,mul_inv_cancel₀ ap.ne',one_mul]
  have aB : A*b = κ := by unfold b; field_simp [Ap.ne']
  have bB : B*b = κ*a⁻¹ := by rw [BB,mul_right_comm,aB]
  have c : (A+B)*b = κ*(1+a⁻¹) := by rw [add_mul,aB,bB]; ring
  have uA : (A:ℂ)*((b:ℂ)*w) = (κ:ℂ)*w := by rw [← mul_assoc,← ofReal_mul,aB]
  have uB : (B:ℂ)*((b:ℂ)*w) = ((κ*a⁻¹:ℝ):ℂ)*w := by rw [← mul_assoc,← ofReal_mul,bB]
  have f : reflectionAmplitude B A b w = Complex.exp L := by
    unfold reflectionAmplitude L exteriorPairLog scaleMomentDifference
    rw [scaleStirling_eq_exp_moments Bp Ap p,uA,uB]
  have g : reflectionAmplitude A B b w = Complex.exp (-L) := by
    unfold reflectionAmplitude L exteriorPairLog scaleMomentDifference
    rw [scaleStirling_eq_exp_moments Ap Bp p,uA,uB,neg_sub]
  have D₀ : realExteriorRate A B b-realExteriorRate B A b = D := exterior_real_gap_rate ha hk
  have exp_eq : Complex.exp L*Complex.exp (-X) = Complex.exp (-(D*w))*Complex.exp (-L) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    unfold X exteriorPairExponent
    change L-(D*w+2*L) = _
    ring
  change exteriorPairAmplitude A B b z t ε = barnesGaussianNormalized (κ*(1+a⁻¹)) 1 w*
    (Complex.exp L*(1+ε*Complex.exp (-X)))
  unfold exteriorPairAmplitude
  change barnesGaussianNormalized ((A+B)*b) 1 w*
    (reflectionAmplitude B A b w+ε*Complex.exp (-((realExteriorRate A B b-realExteriorRate B A b)*w))*
      reflectionAmplitude A B b w) = _
  have sum : Complex.exp L*(1+ε*Complex.exp (-X)) =
      Complex.exp L+ε*Complex.exp (-(D*w))*Complex.exp (-L) := by
    calc
      _ = Complex.exp L+ε*(Complex.exp L*Complex.exp (-X)) := by ring
      _ = _ := by rw [exp_eq]; ring
  rw [c,D₀,f,g,sum]

theorem exteriorPairLog_norm_le {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) {w : ℂ} (hw : 0 < w.re) :
    ‖exteriorPairLog a κ w‖ ≤ (-Real.log a⁻¹)/2 := by
  have ep : 0 < a⁻¹ := by positivity
  have E := norm_scaled_moment_difference (mul_pos hk ep) hk hw
  rw [Real.log_mul hk.ne' ep.ne',add_sub_cancel_left,abs_of_nonpos
    (Real.log_nonpos ep.le (inv_lt_one_of_one_lt₀ ha).le)] at E
  exact E

private theorem ray_eq_angularPoint {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    leftBetaRay h t = angularBinetPoint t (Real.arctan (Real.pi/h)) := by
  calc
    _ = (‖leftBetaRay h t‖:ℂ)*Complex.exp (((leftBetaRay h t).arg:ℂ)*I) :=
      (norm_mul_exp_arg_mul_I _).symm
    _ = _ := by rw [norm_leftBetaRay ht.le,arg_leftBetaRay hh ht,angularBinetPoint]

theorem exteriorPairLog_eq_angular {a κ t : ℝ} (hh : 0 < clock a (a/κ^2)) (ht : 0 < t) :
    exteriorPairLog a κ (leftBetaRay (clock a (a/κ^2)) t) =
      angularScaleLog (κ*a⁻¹) κ (exteriorFastAngle a κ) t := by
  rw [ray_eq_angularPoint hh ht]
  unfold exteriorPairLog scaleMomentDifference angularScaleLog angularBinetPoint exteriorFastAngle
  simp only [ofReal_mul,mul_assoc]

theorem exterior_pair_factor_size {a κ t : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) (ht : 0 < t) {ε : ℂ} (he : ε = 1 ∨ ε = -1) :
    let w := leftBetaRay (clock a (a/κ^2)) t
    let X := exteriorPairExponent a κ w
    let M := 1+ε*Complex.exp (-X)
    let F := Complex.exp (exteriorPairLog a κ w)*M
    let q := exteriorParityScale a ε
    (1/25)*‖F‖ ≤ F.re ∧ q/4000 ≤ ‖M‖ := by
  let h := clock a (a/κ^2)
  let δ := exteriorFastAngle a κ
  let θ := exteriorProjectionAngle a κ
  let w := leftBetaRay h t
  let η := a⁻¹
  let B := κ*η
  let L := exteriorPairLog a κ w
  let X := exteriorPairExponent a κ w
  let M := 1+ε*Complex.exp (-X)
  let q := exteriorParityScale a ε
  have hp := zero_lt_one.trans_le hh
  have wp : 0 < w.re := leftBetaRay_re_pos hp ht
  have ep : 0 < η := by unfold η; positivity
  have el : η < 1 := inv_lt_one_of_one_lt₀ ha
  have Bp : 0 < B := mul_pos hk ep
  have Bκ : B ≤ κ := mul_le_of_le_one_right hk.le el.le
  have wn : ‖w‖ = t := norm_leftBetaRay ht.le
  have dop : 0 < 1-η := sub_pos.mpr el
  have δI : δ ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨Real.arctan_pos.mpr (div_pos Real.pi_pos hp),Real.arctan_lt_pi_div_two _⟩
  have th := exteriorProjectionAngle_mem ha hk hk₂ hh
  have thp : θ < Real.pi/2 := by linarith only [th.2,Real.pi_gt_d4]
  have K := exteriorGapRate_sector ha hk hk₂ hh ht
  have LS : InRightSector (Real.tan θ) L := by
    have J := scaleMomentDifference_sector Bp Bκ wp
    have W : |w.im|/w.re = Real.tan δ := by
      have wi : 0 ≤ w.im := by
        rw [(leftBetaRay_parts h t).2]
        exact div_nonneg (mul_nonneg Real.pi_pos.le ht.le) (betaClockNorm_pos h).le
      rw [abs_of_nonneg wi,← Complex.tan_arg,arg_leftBetaRay hp ht]
      rfl
    rw [W] at J
    exact J.mono (Real.strictMonoOn_tan.monotoneOn ⟨by linarith only [δI.1,Real.pi_pos],δI.2⟩
      ⟨by linarith only [th.1,Real.pi_pos],thp⟩ (le_max_left _ _))
  have Xs : InRightSector (Real.tan θ) X := K.1.add (LS.real_mul (show (0:ℝ) ≤ 2 by norm_num))
  have D : (1/10)*κ*(1-η)*t ≤ (exteriorGapRate a κ*w).re := K.2
  have Xp : 0 < X.re := by
    have e : X.re = (exteriorGapRate a κ*w).re+2*L.re := by unfold X exteriorPairExponent; simp [add_re,mul_re,L]
    rw [e]
    have H : 0 < (1/10)*κ*(1-η)*t := by positivity
    linarith only [H,D,LS.1]
  have LM : |L.im| ≤ (1/2)*min δ (-Real.log η) := by
    rw [mul_min_of_nonneg _ _ (show (0:ℝ) ≤ 1/2 by norm_num)]
    refine le_min ?_ ?_
    · unfold L
      rw [exteriorPairLog_eq_angular hp ht]
      exact (angularScaleLog_im_bound Bp hk ht δI).trans_eq (by ring)
    · exact ((abs_im_le_norm _).trans (exteriorPairLog_norm_le ha hk wp)).trans_eq (by ring)
  have Ms := expPair_sector Xs Xp (Real.tan_nonneg_of_nonneg_of_le_pi_div_two th.1 thp.le) he
  refine ⟨re_exp_mul_ge_norm Ms.2 ⟨th.1,thp⟩
    (by linarith only [exterior_projectionAngle_bound ha hk hk₂ hh,LM]),?_⟩
  change q/4000 ≤ ‖M‖
  rcases he with hε|hε
  · unfold q exteriorParityScale M
    rw [hε,ite_eq_left rfl,one_mul]
    exact (show (1:ℝ)/4000 ≤ 1/100 by norm_num).trans (expPair_even_norm_lower th Xs Xp)
  · have Xlo : (1-η)/2000 ≤ X.re := by
      have e : X.re = (exteriorGapRate a κ*w).re+2*L.re := by unfold X exteriorPairExponent; simp [add_re,mul_re,L]
      rw [e]
      rcases le_or_gt (1/200:ℝ) (κ*t) with H|H
      · have I := mul_le_mul_of_nonneg_right H dop.le
        nlinarith only [I,D,LS.1]
      · have C : κ*‖w‖ ≤ 1/200 := by rw [wn]; exact H.le
        have J := scaleMomentDifference_re_near_zero Bp Bκ wp (leftBetaRay_cos_lower hh ht) C
        have B₀ : B/κ = η := by unfold B; field_simp [hk.ne']
        rw [B₀] at J
        change (1/4)*(1-η) ≤ L.re at J
        have A := K.1.1
        change 0 ≤ (exteriorGapRate a κ*w).re at A
        linarith only [A,J,dop]
    have Q : (1-η)/4000 ≤ X.re/(1+X.re) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have E := mul_le_mul_of_nonneg_right (show 1-η ≤ 1 by linarith only [ep]) Xp.le
      nlinarith only [Xlo,E,Xp]
    have E : q = 1-η := by unfold q exteriorParityScale η; rw [hε,ite_eq_right (by norm_num)]
    rw [E]
    exact Q.trans ((real_exp_one_sub_lower Xp).trans (Ms.1.trans (re_le_norm _)))

theorem exterior_pair_factor_low {a κ m ρ t : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) (ht : 0 < t) (hm : 0 < m)
    (hρ : ρ = (κ*a⁻¹)*betaClockNorm (clock a (a/κ^2))) (hu : ρ*t/m ≤ 1)
    {ε : ℂ} (he : ε = 1 ∨ ε = -1) :
    let w := leftBetaRay (clock a (a/κ^2)) t
    ‖1+ε*Complex.exp (-(exteriorPairExponent a κ w))‖ ≤ 16*(m+1)*exteriorParityScale a ε := by
  let w := leftBetaRay (clock a (a/κ^2)) t
  let X := exteriorPairExponent a κ w
  let d := 1-a⁻¹
  let q := exteriorParityScale a ε
  have ep : 0 < a⁻¹ := by positivity
  have el : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have dp : 0 < d := sub_pos.mpr el
  have wp : 0 < w.re := leftBetaRay_re_pos (zero_lt_one.trans_le hh) ht
  have wn : ‖w‖ = t := norm_leftBetaRay ht.le
  have xp : 0 ≤ X.re := by
    have g := (exteriorGapRate_sector ha hk hk₂ hh ht).1.1
    have Lp := (scaleMomentDifference_sector (mul_pos hk ep) (mul_le_of_le_one_right hk.le el.le) wp).1
    change 0 ≤ (exteriorPairLog a κ w).re at Lp
    change 0 ≤ (exteriorGapRate a κ*w).re at g
    have E : X.re = (exteriorGapRate a κ*w).re+2*(exteriorPairLog a κ w).re := by
      unfold X exteriorPairExponent
      simp [add_re,mul_re]
    rw [E]
    exact add_nonneg g (mul_nonneg (by norm_num) Lp)
  have e : ‖Complex.exp (-X)‖ ≤ 1 := by rw [norm_exp,neg_re]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr xp)
  have nε : ‖ε‖ = 1 := by rcases he with e|e <;> simp [e]
  have B : ‖1+ε*Complex.exp (-X)‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,nε,norm_one,one_mul]
    linarith only [e]
  change ‖1+ε*Complex.exp (-X)‖ ≤ 16*(m+1)*q
  rcases he with hε|hε
  · have Q : q = 1 := by unfold q exteriorParityScale; rw [hε,ite_eq_left rfl]
    rw [Q]
    linarith only [B,hm]
  · have Q : q = d := by unfold q exteriorParityScale d; rw [hε,ite_eq_right (by norm_num)]
    rw [Q]
    rcases le_or_gt (1/2:ℝ) a⁻¹ with ηh|ηh
    · have rp : 1/2 ≤ ρ := hρ.symm ▸ exterior_radial_rate_lower ha hk ηh
      have M := (div_le_one hm).mp hu
      have T : t ≤ 2*m := by
        have h := mul_le_mul_of_nonneg_right rp ht.le
        nlinarith only [M,h]
      have L : ‖exteriorPairLog a κ w‖ ≤ d := by
        apply (exteriorPairLog_norm_le ha hk wp).trans
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ep)
        rw [Real.log_inv] at h
        have a₀ : (a⁻¹)⁻¹-1 = d/a⁻¹ := by unfold d; field_simp [ep.ne']
        rw [a₀] at h
        have K : d/a⁻¹ ≤ 2*d := (div_le_iff₀ ep).mpr
          (by nlinarith only [mul_le_mul_of_nonneg_right ηh dp.le])
        linarith only [h,K]
      have xx : ‖X‖ ≤ 7*d*t+2*d := by
        unfold X exteriorPairExponent
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul,wn,show ‖(2:ℂ)‖ = 2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_right (exteriorGapRate_norm_le ha hk hk₂) ht.le)
          (mul_le_mul_of_nonneg_left L (by norm_num))
      have S := norm_exp_sub_exp_le (z := 0) (w := -X) (M := 0) (by simp) (by rw [neg_re]; exact neg_nonpos.mpr xp)
      simp only [Complex.exp_zero,Real.exp_zero,one_mul,sub_neg_eq_add,zero_add] at S
      rw [hε,neg_one_mul,← sub_eq_add_neg]
      have r := mul_le_mul_of_nonneg_right T dp.le
      exact S.trans (xx.trans (by nlinarith only [r,dp,mul_nonneg hm.le dp.le]))
    · have hd : 1/2 ≤ d := by unfold d; linarith only [ηh]
      exact B.trans (by nlinarith only [hd,mul_nonneg hm.le dp.le])

end GLZ.ExteriorGamma
