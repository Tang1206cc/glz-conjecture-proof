module

public import GLZ.SaddleRadialProjection
import Mathlib.Analysis.Real.Pi.Bounds

/-! The larger reflected radial rate makes the separate reflected
saddle contribution strictly smaller than the main projection. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter GLZ.GammaExpectation

private theorem saddle_reflected_gap_decay {p : ℝ} (hp : 200 ≤ p) :
    (11/10:ℝ)^(-p) ≤ (2:ℝ)⁻¹^25 := by
  calc
    _ ≤ (11/10:ℝ)^(-(200:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hp)
    _ = ((11/10:ℝ)^8)⁻¹^25 := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 11/10),show (200:ℝ) = ((200:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,show (200:ℕ) = 8*25 by decide,pow_mul,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by norm_num)) _

private theorem saddle_reflected_rate_split {m a t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t)
    (h : max (1+t) (11/10) ≤ a) :
    a^(1-m) ≤ (11/10:ℝ)^(-((m-1)/2))*(1+t)^(-((m-1)/2)) := by
  have ap : 0 < a := (by norm_num : (0:ℝ) < 11/10).trans_le ((le_max_right _ _).trans h)
  let p := -((m-1)/2)
  have pn : p ≤ 0 := by unfold p; linarith only [hm]
  have e : a^(1-m) = a^p*a^p := by rw [← Real.rpow_add ap]; congr 1; unfold p; ring
  rw [e]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (by norm_num) ((le_max_right _ _).trans h) pn)
    (Real.rpow_le_rpow_of_nonpos (by positivity) ((le_max_left _ _).trans h) pn)
    (Real.rpow_nonneg ap.le _) (Real.rpow_nonneg (by norm_num) _)

private theorem saddle_reflected_mass_majorant {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) :
    let p := (m-1)/2
    let E (t : ℝ) := (1+t)^(-p)*(3*t^(-(1/2):ℝ)+62*Real.sqrt (m/Λ))
    IntegrableOn E (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), E t) ≤ 36*gammaRadialMass (1/2) m := by
  let p := (m-1)/2
  let K := fun t : ℝ => (1+t)^(-p)
  let H := fun t : ℝ => K t*t^(-(1/2):ℝ)
  let q := p/2
  let M := gammaRadialMass (1/2) m
  have mp : 0 < m := by linarith only [hm]
  have lp : 0 < Λ := by linarith only [hΛ]
  have pp : 1 < p := by unfold p; linarith only [hm]
  have qp : 0 < q := by unfold q; linarith only [pp]
  have K₀ (t : ℝ) (ht : 0 < t) : 0 ≤ K t := Real.rpow_nonneg (by positivity) _
  have Q (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : H t ≤ gammaRadialWeight (1/2) q t := by
    have f := saddlePower_exp_upper (show 0 ≤ p by linarith only [pp]) ht.1.le ht.2
    have e : p/(1+1) = q := by unfold q; norm_num
    rw [e] at f
    unfold H K gammaRadialWeight
    rw [show (1/2-1:ℝ) = -(1/2) by norm_num,mul_comm (t^(-(1/2):ℝ))]
    exact mul_le_mul_of_nonneg_right f (Real.rpow_nonneg ht.1.le _)
  have IK := (saddle_radial_power_tail (T := 0) (by norm_num) pp).1
  have KE : (∫ t in Ioi (0:ℝ), K t) = 1/(p-1) := by
    have x := (saddle_radial_power_tail (T := 0) (by norm_num) pp).2
    simpa only [K,add_zero,Real.one_rpow] using x
  have A : (∫ t in Ioi (0:ℝ), K t) ≤ 3/m := by
    rw [KE]
    exact (div_le_div_iff₀ (sub_pos.mpr pp) mp).mpr (by unfold p; linarith only [hm])
  have HC : ContinuousOn H (Ioi 0) := by
    intro t (ht : 0 < t)
    have a := Real.continuousAt_rpow_const (1+t) (-p) (Or.inl (by positivity))
    have b := Real.continuousAt_rpow_const t (-(1/2:ℝ)) (Or.inl ht.ne')
    exact ((a.comp (by fun_prop : ContinuousAt (fun t : ℝ => 1+t) t)).mul b).continuousWithinAt
  have posH (t : ℝ) (ht : 0 < t) : 0 ≤ H t :=
    mul_nonneg (K₀ t ht) (Real.rpow_nonneg ht.le _)
  have a : IntegrableOn H (Ioc 0 1) := by
    apply ((gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) qp).mono_set
      Ioc_subset_Ioi_self).mono' ((HC.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) 1) (μ := volume) measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (posH t ht.1)]
    exact Q t ht
  have b : IntegrableOn H (Ioi 1) := by
    apply (IK.mono_set (Ioi_subset_Ioi zero_le_one)).mono'
      ((HC.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (s := Ioi (1:ℝ)) (μ := volume) measurableSet_Ioi] with t (ht : 1 < t)
    have tp := zero_lt_one.trans ht
    have p : t^(-(1/2):ℝ) ≤ 1 := by
      rw [Real.rpow_neg tp.le,inv_le_one₀ (Real.rpow_pos_of_pos tp _)]
      exact Real.one_le_rpow ht.le (by norm_num)
    rw [Real.norm_of_nonneg (posH t tp)]
    exact mul_le_of_le_one_right (K₀ t tp) p
  have IH : IntegrableOn H (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
    exact ⟨a,b⟩
  have hmass : (∫ t in Ioi (0:ℝ), H t) ≤ 4*M := by
    have C : (∫ t in Ioc (0:ℝ) 1, H t) ≤ gammaRadialMass (1/2) q := by
      rw [← integral_gammaRadialWeight (by norm_num : (0:ℝ) < 1/2) qp]
      have J := gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) qp
      refine (setIntegral_mono_on a (J.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc Q).trans ?_
      apply setIntegral_mono_set J _ (Eventually.of_forall fun t ht => Ioc_subset_Ioi_self ht)
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
      unfold gammaRadialWeight
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    have D : (∫ t in Ioi (1:ℝ), H t) ≤ 3/m := by
      refine (setIntegral_mono_on b (IK.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
        (fun t (ht : 1 < t) => ?_)).trans ?_
      · have tp := zero_lt_one.trans ht
        have h : t^(-(1/2):ℝ) ≤ 1 := by
          rw [Real.rpow_neg tp.le,inv_le_one₀ (Real.rpow_pos_of_pos tp _)]
          exact Real.one_le_rpow ht.le (by norm_num)
        exact mul_le_of_le_one_right (K₀ t tp) h
      · apply le_trans _ A
        apply setIntegral_mono_set IK _ (Eventually.of_forall fun _ (ht : 1 < _) => zero_lt_one.trans ht)
        filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
        exact K₀ t ht
    have E : gammaRadialMass (1/2) q ≤ 3*M := by
      have a : m ≤ 9*q := by unfold q p; linarith only [hm]
      have b : Real.sqrt m ≤ 3*Real.sqrt q := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        rw [mul_pow,Real.sq_sqrt mp.le,Real.sq_sqrt qp.le]
        linarith only [a]
      rw [saddleHalfMass qp,show M = _ from saddleHalfMass mp,← mul_div_assoc]
      apply (div_le_div_iff₀ (Real.sqrt_pos.mpr qp) (Real.sqrt_pos.mpr mp)).mpr
      linarith only [mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg Real.pi)]
    have F : 3/m ≤ M := by
      have a : (3:ℝ) ≤ Real.sqrt m :=
        Real.le_sqrt_of_sq_le (by nlinarith only [hm])
      have b : 1 ≤ Real.sqrt Real.pi := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_d2] : (1:ℝ) ≤ Real.pi)
      rw [show M = _ from saddleHalfMass mp]
      apply (div_le_div_iff₀ mp (Real.sqrt_pos.mpr mp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg m),Real.sq_sqrt mp.le,
        mul_le_mul_of_nonneg_right b mp.le]
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi a b]
    linarith only [C,D,E,F]
  let G (t : ℝ) := 3*H t+(62*Real.sqrt (m/Λ))*K t
  have eq (t : ℝ) : G t = K t*(3*t^(-(1/2):ℝ)+62*Real.sqrt (m/Λ)) := by unfold G H; ring
  have Ig : IntegrableOn G (Ioi 0) := (IH.const_mul 3).add (IK.const_mul _)
  refine ⟨Ig.congr (Eventually.of_forall eq),?_⟩
  rw [← integral_congr_ae (Eventually.of_forall eq)]
  have eqG : (∫ t in Ioi (0:ℝ), G t) =
      3*(∫ t in Ioi (0:ℝ), H t)+(62*Real.sqrt (m/Λ))*(∫ t in Ioi (0:ℝ), K t) := by
    unfold G
    rw [integral_add (IH.const_mul 3) (IK.const_mul _),integral_const_mul,integral_const_mul]
  rw [eqG]
  have Scale : (62*Real.sqrt (m/Λ))*(3/m) ≤ 24*M := by
    have B : (8:ℝ) ≤ Real.sqrt Λ*Real.sqrt Real.pi := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt lp.le,Real.sq_sqrt Real.pi_pos.le]
      nlinarith only [mul_le_mul hΛ (show (3:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_d2])
        (by norm_num) lp.le]
    rw [Real.sqrt_div mp.le,show M = _ from saddleHalfMass mp]
    have C : 186 ≤ 24*(Real.sqrt Λ*Real.sqrt Real.pi) := by linarith only [B]
    have mS := Real.sqrt_pos.mpr mp
    have lS := Real.sqrt_pos.mpr lp
    have P : 62*(Real.sqrt m/Real.sqrt Λ)*(3/m) = 186/(Real.sqrt Λ*Real.sqrt m) := by
      field_simp [mp.ne',mS.ne',lS.ne']
      nlinarith only [Real.sq_sqrt mp.le]
    rw [P]
    apply (div_le_iff₀ (mul_pos lS mS)).mpr
    calc
      186 ≤ 24*(Real.sqrt Λ*Real.sqrt Real.pi) := C
      _ = 24*(Real.sqrt Real.pi/Real.sqrt m)*(Real.sqrt Λ*Real.sqrt m) := by
        field_simp [mS.ne'] <;> ring
  have B := mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ 62*Real.sqrt (m/Λ))
  linarith only [hmass,B,Scale]

theorem saddleReflected_projection {m Λ A₀ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) (hA : 0 ≤ A₀)
    {F : ℝ → ℂ} (iF : IntegrableOn F (Ioi 0)) {a : ℝ → ℝ}
    (gap : ∀ t > 0, max (1+t) (11/10) ≤ a t)
    (bound : ∀ t > 0, ‖F t‖ ≤ (100*A₀)*(a t)^(1-m)*
      (3*t^(-(1/2):ℝ)+62*Real.sqrt (m/Λ))) :
    ‖∫ t in Ioi (0:ℝ), F t‖ ≤ (1/1000)*A₀*gammaRadialMass (1/2) m := by
  let p := (m-1)/2
  let E (t : ℝ) := (1+t)^(-p)*(3*t^(-(1/2):ℝ)+62*Real.sqrt (m/Λ))
  let D := (2:ℝ)⁻¹^25
  have D₀ : 0 ≤ D := by unfold D; positivity
  have mp : 0 < m := by linarith only [hm]
  have p₀ : 200 ≤ p := by unfold p; linarith only [hm]
  obtain ⟨ei,eb⟩ := saddle_reflected_mass_majorant hm hΛ
  change IntegrableOn E (Ioi 0) at ei
  change (∫ t in Ioi (0:ℝ), E t) ≤ _ at eb
  have ae : ‖∫ t in Ioi (0:ℝ), F t‖ ≤ ∫ t in Ioi (0:ℝ), ((100*A₀)*D)*E t := by
    apply norm_integral_le_of_norm_le (ei.const_mul _)
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
    have h := saddle_reflected_rate_split (show 1 ≤ m by linarith only [hm]) ht.le (gap t ht)
    have x : 0 ≤ 1+t := by have h₁ : 0 < t := ht; positivity
    have h' := mul_le_mul_of_nonneg_right (saddle_reflected_gap_decay p₀) (Real.rpow_nonneg x (-p))
    have post : 0 ≤ 3*t^(-(1/2):ℝ)+62*Real.sqrt (m/Λ) := by
      exact add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)) (by positivity)
    exact (bound t ht).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.trans h') (by positivity)) post).trans_eq (by unfold E; ring))
  rw [integral_const_mul] at ae
  refine ae.trans ((mul_le_mul_of_nonneg_left eb (by positivity)).trans ?_)
  have P : 0 ≤ gammaRadialMass (1/2) m :=
    (gammaRadialMass_pos (by norm_num : (0:ℝ) < 1/2) mp).le
  calc
    _ = ((100*36)*D)*(A₀*gammaRadialMass (1/2) m) := by ring
    _ ≤ (1/1000)*(A₀*gammaRadialMass (1/2) m) :=
      mul_le_mul_of_nonneg_right (by norm_num [D]) (mul_nonneg hA P)
    _ = _ := by ring

end GLZ.PositivePhase
