module

public import GLZ.ExteriorEtaCells
public import GLZ.BarnesGeometry
public import GLZ.ExteriorRealContinuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometry of the exterior wave pair. The fast clock determines the
common ray and the rate difference stays in a sector with a positive
real projection. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock GLZ.RationalIntervals

noncomputable def exteriorEtaOffset (η : ℝ) : ℝ := 1+η*Real.log η/(1-η)

theorem exteriorEtaOffset_nonneg {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) : 0 ≤ exteriorEtaOffset η := by
  have p := Real.log_le_sub_one_of_pos (inv_pos.mpr hη.1)
  rw [Real.log_inv] at p
  have q := mul_le_mul_of_nonneg_left p hη.1.le
  rw [mul_sub,mul_inv_cancel₀ hη.1.ne',mul_one] at q
  unfold exteriorEtaOffset
  have S := (le_div_iff₀ (sub_pos.mpr hη.2)).mpr (show (-1:ℝ)*(1-η) ≤ η*Real.log η by linarith only [q])
  linarith only [S]

theorem exteriorEtaOffset_le_one {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 1) : exteriorEtaOffset η ≤ 1 := by
  unfold exteriorEtaOffset
  have q := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη.1.le
    (Real.log_nonpos hη.1.le hη.2.le)) (sub_nonneg.mpr hη.2.le)
  linarith only [q]

theorem exteriorEtaOffset_anti : AntitoneOn exteriorEtaOffset (Ioo (0:ℝ) 1) := by
  have d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt exteriorEtaOffset ((Real.log t+1-t)/(1-t)^2) t := by
    have Y := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.1.ne')
    have D := (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
    have H := (Y.div D (sub_pos.mpr ht.2).ne').const_add 1
    change HasDerivAt exteriorEtaOffset _ t at H
    convert H using 1
    simp only [Pi.sub_apply,Pi.mul_apply,id_eq,one_mul,zero_sub,mul_inv_cancel₀ ht.1.ne']
    field_simp [(sub_pos.mpr ht.2).ne']
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have hp : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
  rw [(d t hp).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [Real.log_le_sub_one_of_pos hp.1]) (sq_nonneg _)

private theorem exteriorEtaOffset_lower_of_exp {q : ℝ} (p : q ∈ Ioo (0:ℝ) 1) {L : ℝ}
    (hL : q⁻¹ ≤ Real.exp L) :
    1-q*L/(1-q) ≤ exteriorEtaOffset q := by
  have h := Real.log_le_log (inv_pos.mpr p.1) hL
  rw [Real.log_inv,Real.log_exp] at h
  unfold exteriorEtaOffset
  have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (show -L ≤ Real.log q by linarith only [h])
    p.1.le) (sub_nonneg.mpr p.2.le)
  rw [mul_neg,neg_div] at a
  linarith only [a]

private theorem exteriorEtaOffset_one_fifth : (59/100:ℝ) ≤ exteriorEtaOffset (1/5) := by
  have A := (expHornerBound_contains (q := 41/25) (by decide +kernel)).1
  have B : (5:ℚ) ≤ (expHornerBound (41/25)).lower := by decide +kernel
  have C := (Rat.cast_le (K := ℝ)).mpr B
  push_cast at A C
  have D := exteriorEtaOffset_lower_of_exp (show (1/5:ℝ) ∈ Ioo 0 1 by norm_num)
    (show (1/5:ℝ)⁻¹ ≤ Real.exp (41/25) by norm_num; exact C.trans A)
  linarith only [D]

private theorem exteriorEtaOffset_half : (3/10:ℝ) ≤ exteriorEtaOffset (1/2) := by
  have A := (expHornerBound_contains (q := 7/10) (by decide +kernel)).1
  have B : (2:ℚ) ≤ (expHornerBound (7/10)).lower := by decide +kernel
  have C := (Rat.cast_le (K := ℝ)).mpr B
  push_cast at A C
  have D := exteriorEtaOffset_lower_of_exp (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num)
    (show (1/2:ℝ)⁻¹ ≤ Real.exp (7/10) by norm_num; exact C.trans A)
  linarith only [D]

private theorem exteriorEtaOffset_three_fifths : (23/100:ℝ) ≤ exteriorEtaOffset (3/5) := by
  have A := (expHornerBound_contains (q := 513/1000) (by decide +kernel)).1
  have B : (5/3:ℚ) ≤ (expHornerBound (513/1000)).lower := by decide +kernel
  have C := (Rat.cast_le (K := ℝ)).mpr B
  push_cast at A C
  have D := exteriorEtaOffset_lower_of_exp (show (3/5:ℝ) ∈ Ioo 0 1 by norm_num)
    (show (3/5:ℝ)⁻¹ ≤ Real.exp (513/1000) by norm_num; exact C.trans A)
  linarith only [D]

noncomputable def exteriorDifferenceOffset (a κ : ℝ) : ℝ := exteriorEtaOffset a⁻¹-Real.log κ

theorem exteriorVelocityGap_eq_offset {a κ : ℝ} (ha : 1 < a) :
    exteriorVelocityGap a κ = κ*(1-a⁻¹)*exteriorDifferenceOffset a κ := by
  have en : 1-a⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)).ne'
  unfold exteriorVelocityGap exteriorDifferenceOffset exteriorEtaOffset
  rw [Real.log_inv]
  field_simp [en]
  ring

private theorem station_value_le_two {x : ℝ} (hx : 0 ≤ x) :
    2*Real.cosh (Real.arsinh x)-2*x*Real.arsinh x ≤ 2 := by
  let F (x : ℝ) := 2*Real.cosh (Real.arsinh x)-2*x*Real.arsinh x
  have d (t : ℝ) : HasDerivAt F (-2*Real.arsinh t) t := by
    have Q := Real.hasDerivAt_arsinh t
    have R := (((Real.hasDerivAt_cosh (Real.arsinh t)).comp t Q).const_mul 2).sub
      (((hasDerivAt_id t).const_mul 2).mul Q)
    change HasDerivAt F _ t at R
    convert R using 1
    simp only [id_eq,Real.sinh_arsinh]
    ring
  have M : AntitoneOn F (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(d t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (interior_subset ht)))
  have r := M (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  simpa only [F,Real.arsinh_zero,Real.cosh_zero,mul_one,zero_mul,mul_zero,sub_zero] using r

theorem exteriorStationaryValue_le_two {a κ : ℝ} (ap : 0 < a) (kp : 0 < κ) :
    exteriorStationaryValue a κ ≤ 2 := by
  let y := κ*(1+a⁻¹)/2
  have H := station_value_le_two (show 0 ≤ y by unfold y; positivity)
  unfold exteriorStationaryValue exteriorStation
  convert H using 1 <;> unfold y <;> ring

theorem exterior_differenceOffset_lower {a κ : ℝ} (ha : 1 < a) (kp : 0 < κ) (k₂ : κ^2 ≤ 2) :
    -(7/20:ℝ) ≤ exteriorDifferenceOffset a κ := by
  have e : a⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨by positivity,inv_lt_one_of_one_lt₀ ha⟩
  have k : κ ≤ Real.sqrt 2 := (Real.le_sqrt kp.le (by norm_num)).mpr k₂
  have l := (Real.log_le_log kp k).trans log_sqrt_two_bounds.2
  unfold exteriorDifferenceOffset
  linarith only [l,exteriorEtaOffset_nonneg e]

theorem exterior_fast_clock_upper {a κ : ℝ} (ha : 1 < a) (kp : 0 < κ) (k₂ : κ^2 ≤ 2) :
    (κ*a⁻¹)*clock a (a/κ^2) ≤ 2+(7/20)*κ*(1-a⁻¹) := by
  rw [← exteriorStationaryValue_eq_clock ha kp,exteriorVelocityGap_eq_offset ha]
  have l := exterior_differenceOffset_lower ha kp k₂
  have p := mul_le_mul_of_nonneg_left l (mul_nonneg kp.le (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ ha).le))
  linarith only [p,exteriorStationaryValue_le_two (zero_lt_one.trans ha) kp]

theorem exterior_rate_le_curvature {a κ : ℝ} (ha : 1 < a) (kp : 0 < κ) (k₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) :
    (κ*a⁻¹)*betaClockNorm (clock a (a/κ^2)) ≤ (8/5)*barnesCurvature (κ*(1+a⁻¹)) 1 := by
  let η := a⁻¹
  let h := clock a (a/κ^2)
  let f := κ*η
  let K := κ*(1+η)
  have ep : 0 < η := inv_pos.mpr (zero_lt_one.trans ha)
  have el : η ≤ 1 := (inv_lt_one_of_one_lt₀ ha).le
  have fp : 0 < f := mul_pos kp ep
  have hp : 0 < h := zero_lt_one.trans_le hh
  have P := exterior_fast_clock_upper ha kp k₂
  have k : κ ≤ 283/200 := (sq_le_sq₀ kp.le (by norm_num)).mp (k₂.trans (by norm_num))
  have R : f*h ≤ 5/2 := by
    have q := mul_le_mul (mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 7/20 by norm_num))
      (show 1-η ≤ 1 by linarith only [ep]) (sub_nonneg.mpr el) (by norm_num)
    change f*h ≤ 2+(7/20)*κ*(1-η) at P
    linarith only [P,q]
  have x : f ≤ K/2 := by unfold f K; nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr el)]
  have p : Real.pi*(K/2) ≤ (79/50)*K := by
    have H : Real.pi ≤ 79/25 := by linarith only [Real.pi_lt_d4]
    unfold K
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0 ≤ κ*(1+η) by positivity)]
  have I := (mul_le_mul_of_nonneg_left x Real.pi_pos.le).trans p
  change f*betaClockNorm h ≤ (8/5)*barnesCurvature K 1
  apply (sq_le_sq₀ (mul_nonneg fp.le (betaClockNorm_pos h).le)
    (show 0 ≤ (8/5)*barnesCurvature K 1 by unfold barnesCurvature; positivity)).mp
  rw [mul_pow f (betaClockNorm h) 2,betaClockNorm_sq,mul_pow (8/5:ℝ) (barnesCurvature K 1) 2]
  have A : barnesCurvature K 1^2 = K^2+4 := by
    unfold barnesCurvature
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [A]
  have r := pow_le_pow_left₀ (mul_pos fp hp).le R 2
  have i := pow_le_pow_left₀ (mul_pos Real.pi_pos fp).le I 2
  nlinarith only [r,i,sq_nonneg K]

noncomputable def exteriorDifferenceAngle (a κ : ℝ) : ℝ :=
  Real.pi/2-Real.arctan (2*exteriorDifferenceOffset a κ/Real.pi)

private theorem exteriorDifferenceAngle_upper {a κ B : ℝ} (B₀ : 0 ≤ B)
    (hb : -B ≤ exteriorDifferenceOffset a κ) :
    exteriorDifferenceAngle a κ ≤ Real.pi/2+2*B/Real.pi := by
  have E : -(2*B/Real.pi) ≤ 2*exteriorDifferenceOffset a κ/Real.pi :=
    (neg_div _ _).symm.le.trans (div_le_div_of_nonneg_right (by linarith only [hb]) Real.pi_pos.le)
  have Q := Real.arctan_le_arctan_iff.mpr E
  rw [Real.arctan_neg] at Q
  unfold exteriorDifferenceAngle
  linarith only [Q,Real.arctan_le_self (show 0 ≤ 2*B/Real.pi by positivity)]

private theorem exteriorDifferenceAngle_le_small {a κ : ℝ} (hg : 1/5 ≤ exteriorDifferenceOffset a κ) :
    exteriorDifferenceAngle a κ ≤ 3/2 := by
  have P : (3/25:ℝ) ≤ 2*exteriorDifferenceOffset a κ/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith only [hg,Real.pi_lt_d4]
  have H := (arctanPolynomial_le (by norm_num : (0:ℝ) ≤ 3/25)).trans (Real.arctan_le_arctan_iff.mpr P)
  unfold exteriorDifferenceAngle
  norm_num [arctanPolynomial] at H
  linarith only [H,Real.pi_lt_d4]

theorem exterior_differenceAngle_clock_bound {a κ : ℝ} (ha : 1 < a) (kp : 0 < κ) (k₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) :
    exteriorDifferenceAngle a κ-(1/2)*Real.arctan (Real.pi/clock a (a/κ^2)) ≤ 153/100 := by
  let η := a⁻¹
  let h := clock a (a/κ^2)
  let δ := Real.arctan (Real.pi/h)
  let ψ := exteriorDifferenceAngle a κ
  have ep : η ∈ Ioo (0:ℝ) 1 := ⟨by unfold η; positivity,inv_lt_one_of_one_lt₀ ha⟩
  have hp : 0 < h := zero_lt_one.trans_le hh
  have dp : 0 < δ := Real.arctan_pos.mpr (div_pos Real.pi_pos hp)
  have ku : κ ≤ 283/200 := (sq_le_sq₀ kp.le (by norm_num)).mp (k₂.trans (by norm_num))
  have kLog : Real.log κ ≤ 7/20 := (Real.log_le_log kp ((Real.le_sqrt kp.le (by norm_num)).mpr k₂)).trans
    log_sqrt_two_bounds.2
  change ψ-(1/2)*δ ≤ _
  rcases le_or_gt κ (4/5) with k | k
  · have q := (expHornerBound_contains (q := 1/5) (by decide +kernel)).2
    have A : (expHornerBound (1/5)).upper ≤ (5/4:ℚ) := by decide +kernel
    have C := (Rat.cast_le (K := ℝ)).mpr A
    push_cast at q C
    have V : Real.exp (1/5) ≤ κ⁻¹ := by
      have m := inv_anti₀ kp k
      exact (q.trans C).trans (by convert m using 1 <;> norm_num)
    have F := Real.log_le_log (Real.exp_pos _) V
    rw [Real.log_exp,Real.log_inv] at F
    have K : 1/5 ≤ exteriorDifferenceOffset a κ := by unfold exteriorDifferenceOffset; linarith only [F,exteriorEtaOffset_nonneg ep]
    linarith only [exteriorDifferenceAngle_le_small K,dp]
  rcases le_or_gt η (1/5) with e | e
  · have t := exteriorEtaOffset_one_fifth.trans
      (exteriorEtaOffset_anti ep (by norm_num : (1/5:ℝ) ∈ Ioo 0 1) e)
    have K : 1/5 ≤ exteriorDifferenceOffset a κ := by
      unfold exteriorDifferenceOffset
      linarith only [t,kLog]
    linarith only [exteriorDifferenceAngle_le_small K,dp]
  have lower {η₀ x : ℝ} (η₀p : 0 ≤ η₀) (he : η₀ ≤ η) (xp : 0 ≤ x)
      (num : x*(2+(7/20)*(283/200)*(1-η₀)) ≤ 3*(4/5)*η₀) : arctanPolynomial x ≤ δ := by
    have a := mul_le_mul (mul_le_mul_of_nonneg_left ku (show (0:ℝ) ≤ 7/20 by norm_num))
      (sub_le_sub_left he 1) (sub_nonneg.mpr ep.2.le) (by norm_num)
    have B : (κ*η)*h ≤ 2+(7/20)*(283/200)*(1-η₀) := by
      have P := exterior_fast_clock_upper ha kp k₂
      linarith only [P,a]
    have b := mul_le_mul (mul_le_mul Real.pi_gt_three.le k.le (by norm_num) Real.pi_pos.le) he η₀p (by positivity)
    have y : x*((κ*η)*h) ≤ Real.pi*(κ*η) :=
      ((mul_le_mul_of_nonneg_left B xp).trans num).trans (by nlinarith only [b])
    have p : x ≤ Real.pi/h := by
      apply (le_div_iff₀ hp).mpr
      have v := le_of_mul_le_mul_right (show (x*h)*(κ*η) ≤ Real.pi*(κ*η) by linarith only [y]) (mul_pos kp ep.1)
      exact v
    exact (arctanPolynomial_le xp).trans (Real.arctan_le_arctan_iff.mpr p)
  rcases le_or_gt η (1/2) with f | f
  · have D : (19/100:ℝ) ≤ δ := by
      have K := lower (η₀ := 1/5) (x := 1/5) (by norm_num) e.le (by norm_num) (by norm_num)
      norm_num [arctanPolynomial] at K
      linarith only [K]
    have G := exteriorEtaOffset_half.trans (exteriorEtaOffset_anti ep (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) f)
    have H : -(1/20:ℝ) ≤ exteriorDifferenceOffset a κ := by unfold exteriorDifferenceOffset; linarith only [G,kLog]
    have J := exteriorDifferenceAngle_upper (by norm_num) H
    have T : (2*(1/20):ℝ)/Real.pi ≤ 1/30 := (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
    linarith only [J,T,D,Real.pi_lt_d4]
  rcases le_or_gt η (3/5) with f' | f'
  · have D : (45/100:ℝ) ≤ δ := by
      have K := lower (η₀ := 1/2) (x := 1/2) (by norm_num) f.le (by norm_num) (by norm_num)
      norm_num [arctanPolynomial] at K
      linarith only [K]
    have G := exteriorEtaOffset_three_fifths.trans
      (exteriorEtaOffset_anti ep (by norm_num : (3/5:ℝ) ∈ Ioo 0 1) f')
    have H : -(3/25:ℝ) ≤ exteriorDifferenceOffset a κ := by unfold exteriorDifferenceOffset; linarith only [G,kLog]
    have J := exteriorDifferenceAngle_upper (by norm_num) H
    have T : (2*(3/25):ℝ)/Real.pi ≤ 2/25 := (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
    linarith only [J,T,D,Real.pi_lt_d4]
  · have D : (56/100:ℝ) ≤ δ := by
      have K := lower (η₀ := 3/5) (x := 13/20) (by norm_num) f'.le (by norm_num) (by norm_num)
      norm_num [arctanPolynomial] at K
      linarith only [K]
    have H := exterior_differenceOffset_lower ha kp k₂
    have J := exteriorDifferenceAngle_upper (by norm_num) H
    have T : (2*(7/20):ℝ)/Real.pi ≤ 7/30 := (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
    linarith only [J,T,D,Real.pi_lt_d4]

end GLZ.WaveNodes
