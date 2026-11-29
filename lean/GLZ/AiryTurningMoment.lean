module

public import GLZ.PositiveBranchDecomposition
public import GLZ.AiryGammaAverage
public import GLZ.AiryKernelMajorant
public import GLZ.GammaRadialScale
import Mathlib.Analysis.Real.Pi.Bounds

/-! Comparison of the integrated principal branch with the Gamma-weighted
Airy function, using the turning scale at the mean of the Gamma variable. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory GLZ.GammaExpectation GLZ.AirySeries

noncomputable def turningNormalization (A B b : ℝ) (N : ℕ) (γ : ℝ) : ℝ :=
  let W := reflectionClock A B b
  radialMass N W*(gammaWeight (A*b) (B*b) (((N:ℝ)+1)/W)*(Real.pi*γ))

private theorem turning_scale_at_radius {γ t u ν x : ℝ} (hg : 0 < γ) (hu : 0 < u)
    (ht : t = u/γ^3) (hx : 2*(1-ν) = x*γ^2) :
    let v := γ*u^(-1/3:ℝ)
    0 < v ∧ t*v^3 = 1 ∧ 2*t*(1-ν)*v = x*u^(2/3:ℝ) := by
  let v := γ*u^(-1/3:ℝ)
  have A : (u^(-1/3:ℝ))^3 = u⁻¹ := by
    rw [← Real.rpow_mul_natCast hu.le,show (-1/3:ℝ)*(3:ℕ) = -1 by norm_num,Real.rpow_neg_one]
  have B : u*u^(-1/3:ℝ) = u^(2/3:ℝ) := by
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    norm_num
  refine ⟨mul_pos hg (Real.rpow_pos_of_pos hu _),?_,?_⟩
  · rw [ht,mul_pow,A]
    field_simp [hg.ne',hu.ne']
  · rw [ht,← B]
    calc
      _ = (u*u^(-1/3:ℝ))*(2*(1-ν))/γ^2 := by field_simp [hg.ne'] <;> ring
      _ = _ := by rw [hx]; field_simp [hg.ne'] <;> ring

theorem airy_main_branch_error_le {A B b x β γ : ℝ} {N : ℕ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b) (hN : 400 ≤ N)
    (hν : reflectionNu A B b ∈ Ico (9/10:ℝ) 1)
    (hcos : reflectionNu A B b = Real.cos β) (hβ : β ∈ Icc (0:ℝ) (Real.pi/2))
    (hβU : β ≤ 17/50) (hg : 0 < γ) (hgU : γ ≤ 61/500)
    (hB₀ : β/γ ∈ Icc (9/5:ℝ) (137/50))
    (hc : γ^3 = reflectionClock A B b/((N:ℝ)+1))
    (hx : x ∈ Icc (1:ℝ) (1843/250)) (hτ : 2*(1-reflectionNu A B b) = x*γ^2) :
    let W := reflectionClock A B b
    let t₀ := ((N:ℝ)+1)/W
    let m := (N:ℝ)+1
    let M := turningNormalization A B b N γ
    let P := unitAverage m (airyUnitAmplitude (A*b) (B*b) t₀)
    |(brokenBranchMoment A B b 0 N 1).im-M*P*airyValue x| ≤ (299/1000)*M := by
  let a := A*b
  let b₀ := B*b
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let m := (N:ℝ)+1
  let t₀ := m/W
  let w := gammaWeight a b₀
  let Q := w t₀*(Real.pi*γ)
  let D := radialMass N W
  let M := D*Q
  let P := unitAverage m (airyUnitAmplitude a b₀ t₀)
  let f (u : ℝ) := airyUnitAmplitude a b₀ t₀ u*airyValue (x*u^(2/3:ℝ))
  let e (u : ℝ) := gammaWeightRatio a b₀ t₀ u*normalizedTurningMajorant γ (β/γ) u
  let rad (t : ℝ) := t^N*Real.exp (-W*t)
  let F (t : ℝ) := reflectionRadialWeight A B b N t*(schlafliContour ν t).im
  let G (t : ℝ) := rad t*f (t/t₀)
  let E (t : ℝ) := rad t*(e (t/t₀)/Real.pi)
  have mL : 401 ≤ m := by
    have n : (400:ℝ) ≤ N := by exact_mod_cast hN
    unfold m
    linarith only [n]
  have mp : 0 < m := by linarith
  have bP : 0 < b₀ := mul_pos hB hb
  have ba : b₀ ≤ a := mul_le_mul_of_nonneg_right hAB.le hb.le
  have Wp : 0 < W := reflectionClock_pos hB hAB hb hν.2.le
  have tp : 0 < t₀ := div_pos mp Wp
  have qp : 0 < Q := mul_pos (by unfold w gammaWeight; positivity) (mul_pos Real.pi_pos hg)
  have dp : 0 < D := radialMass_pos N Wp
  have νp : 0 < ν := (by norm_num : (0:ℝ) < 9/10).trans_le hν.1
  have scale (t : ℝ) : t/W/t₀ = t/m := by
    unfold t₀
    field_simp [Wp.ne',mp.ne'] <;> ring
  have hF : IntegrableOn F (Ioi 0) ∧
      (brokenBranchMoment A B b 0 N 1).im = ∫ t in Ioi (0:ℝ), F t :=
    brokenMainBranch_im_eq hB hAB hb hν.2 (by omega : 2 ≤ N)
  obtain ⟨if₀,If₀⟩ : UnitIntegrable m f ∧
      |unitAverage m f-P*airyValue x| ≤ 97/500 := airy_gamma_average bP ba tp mL hx
  obtain ⟨ie,Ie⟩ : UnitIntegrable m e ∧ unitAverage m e ≤ 329/1000 :=
    weighted_normalizedTurningMajorant_le bP ba tp mL hg hgU hB₀
  have eq (z : ℝ) : e z/Real.pi = Real.pi⁻¹*e z := by ring
  have ie' : UnitIntegrable m (fun u => e u/Real.pi) := by
    simp_rw [eq]
    exact ie.const_mul _
  have iG : IntegrableOn G (Ioi 0) := by
    apply integrableOn_radial_of_unit Wp N (fun t => f (t/t₀))
    simp_rw [scale]
    exact if₀
  have iE : IntegrableOn E (Ioi 0) := by
    apply integrableOn_radial_of_unit Wp N (fun t => e (t/t₀)/Real.pi)
    simp_rw [scale]
    exact ie'
  have hG : (∫ t in Ioi (0:ℝ), G t) = D*unitAverage m f := by
    unfold G rad
    rw [integral_radial_eq Wp]
    simp_rw [scale]
    rfl
  have hE : (∫ t in Ioi (0:ℝ), E t) = D*(unitAverage m e/Real.pi) := by
    unfold E rad
    rw [integral_radial_eq Wp]
    simp_rw [scale,← mul_div_assoc,integral_div]
    change D*(unitAverage m e/Real.pi) = _
    ring
  have K (t : ℝ) (ht : 0 < t) : |F t/Q-G t| ≤ E t := by
    let u := t/t₀
    let v := γ*u^(-1/3:ℝ)
    let wR := gammaWeightRatio a b₀ t₀ u
    have up : 0 < u := div_pos ht tp
    have wt : t₀*u = t := by unfold u; exact mul_div_cancel₀ _ tp.ne'
    have tu : t = u/γ^3 := by
      have H : γ^3 = W/m := hc
      rw [H]
      unfold u t₀
      field_simp [Wp.ne',mp.ne'] <;> ring
    obtain ⟨vp,vc,vx⟩ : 0 < v ∧ t*v^3 = 1 ∧ 2*t*(1-ν)*v = x*u^(2/3:ℝ) :=
      turning_scale_at_radius hg up tu hτ
    have L := abs_schlafli_sub_airy ht vp vc νp hcos hβ
    change |(schlafliContour ν t).im-v*rayValue (2*t*(1-ν)*v)| ≤ turningContourError ν β t at L
    rw [vx] at L
    have A := normalizedTurningContourError_le hν.1 hg
      ((by norm_num : (0:ℝ) < 9/5).trans_le hB₀.1) up
      (show γ*(β/γ) ≤ 17/50 by simpa only [mul_div_cancel₀ _ hg.ne'] using hβU)
    rw [mul_div_cancel₀ _ hg.ne',← tu] at A
    have wR₀ : 0 ≤ wR := (gammaWeightRatio_pos a b₀ t₀ u).le
    have fact : F t/Q-G t = ((rad t*wR)/(Real.pi*γ))*
        ((schlafliContour ν t).im-v*GLZ.AirySeries.rayValue (x*u^(2/3:ℝ))) := by
      unfold F G f Q airyUnitAmplitude reflectionRadialWeight airyValue wR gammaWeightRatio
      rw [wt]
      change t^N*w t*Real.exp (-W*t)*(schlafliContour ν t).im/(w t₀*(Real.pi*γ))-
        rad t*(u^(-1/3:ℝ)*(w t/w t₀)*(GLZ.AirySeries.rayValue (x*u^(2/3:ℝ))/Real.pi)) = _
      unfold rad v
      field_simp [Real.pi_ne_zero,hg.ne']
      ring
    have R : 0 ≤ rad t*wR := mul_nonneg (by unfold rad; positivity) wR₀
    rw [fact,abs_mul,abs_of_nonneg (div_nonneg R (mul_nonneg Real.pi_pos.le hg.le))]
    apply (mul_le_mul_of_nonneg_left L (div_nonneg R (mul_nonneg Real.pi_pos.le hg.le))).trans
    calc
      _ = (rad t*wR/Real.pi)*(turningContourError ν β t/γ) := by ring
      _ ≤ (rad t*wR/Real.pi)*normalizedTurningMajorant γ (β/γ) u :=
        mul_le_mul_of_nonneg_left A (div_nonneg R Real.pi_pos.le)
      _ = E t := by unfold E e wR; change _ = rad t*(_/Real.pi); ring
  have bBound : |(brokenBranchMoment A B b 0 N 1).im/Q-D*unitAverage m f| ≤ D*(21/200) := by
    rw [hF.2,← hG,← integral_div,← integral_sub (hF.1.div_const _) iG,← Real.norm_eq_abs]
    have H := norm_integral_le_of_norm_le iE (f := fun t => F t/Q-G t) (by
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      exact K t ht)
    exact H.trans (hE.trans_le (mul_le_mul_of_nonneg_left (by
      apply (div_le_iff₀ Real.pi_pos).mpr
      linarith only [Ie,Real.pi_gt_d2]) dp.le))
  have bE : |(brokenBranchMoment A B b 0 N 1).im-M*unitAverage m f| ≤ (21/200)*M := by
    have J := mul_le_mul_of_nonneg_left bBound qp.le
    have e₀ : Q*((brokenBranchMoment A B b 0 N 1).im/Q-D*unitAverage m f) =
        (brokenBranchMoment A B b 0 N 1).im-M*unitAverage m f := by
      unfold M
      field_simp [qp.ne'] <;> ring
    rw [← e₀,abs_mul,abs_of_pos qp]
    exact J.trans_eq (by unfold M; ring)
  have b₁ : |M*unitAverage m f-M*P*airyValue x| ≤ (97/500)*M := by
    rw [mul_assoc M,← mul_sub,abs_mul,abs_of_pos (mul_pos dp qp),mul_comm (97/500:ℝ)]
    exact mul_le_mul_of_nonneg_left If₀ (mul_nonneg dp.le qp.le)
  have T := abs_add_le ((brokenBranchMoment A B b 0 N 1).im-M*unitAverage m f)
    (M*unitAverage m f-M*P*airyValue x)
  change |(brokenBranchMoment A B b 0 N 1).im-M*P*airyValue x| ≤ (299/1000)*M
  rw [show (brokenBranchMoment A B b 0 N 1).im-M*P*airyValue x =
    ((brokenBranchMoment A B b 0 N 1).im-M*unitAverage m f)+
      (M*unitAverage m f-M*P*airyValue x) by ring]
  exact T.trans ((add_le_add bE b₁).trans_eq (by ring))

end GLZ.PositivePhase
