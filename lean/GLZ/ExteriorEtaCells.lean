module

public import GLZ.ExteriorAngleBounds
public import GLZ.RationalExpHorner
import Mathlib.Analysis.Real.Pi.Bounds

/-! A rational mesh for the first exterior angle bound. Every logarithm
enclosure and cell comparison is checked with Lean's kernel reduction. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set GLZ.NegativeClock GLZ.RationalIntervals

private def etaCellLo (i : Fin 120) : ℚ := (i.val:ℚ)/200
private def etaCellHi (i : Fin 120) : ℚ := (i.val+1:ℕ)/200

private def etaCellLogUpperMills : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1612, 1587, 1563, 1540, 1517, 1494, 1472, 1451,
    1430, 1409, 1389, 1369, 1350, 1331, 1312, 1293, 1275, 1258, 1240, 1223,
    1206, 1190, 1174, 1158, 1142, 1126, 1111, 1096, 1081, 1067, 1052, 1038,
    1024, 1010, 997, 983, 970, 957, 944, 931, 919, 906, 894, 882,
    870, 858, 846, 835, 823, 812, 801, 790, 779, 768, 758, 747,
    736, 726, 716, 706, 696, 686, 676, 666, 656, 647, 637, 628,
    619, 609, 600, 591, 582, 573, 565, 556, 547, 539, 530, 522]

private def etaCellLogUpper (i : Fin 120) : ℚ := (etaCellLogUpperMills[i.val]!:ℚ)/1000

private def etaCellStationLower (i : Fin 120) : ℚ :=
  let s := (1+etaCellHi i)^2/2
  2-s+s^2/12-s^3/40

private def etaCellGapUpper (i : Fin 120) : ℚ :=
  let d := 1-etaCellHi i
  (1-etaCellLo i)*(327/500)+etaCellLo i*(-d-d^2/2-d^3/3-d^4/4-d^5/5-d^6/6)

private def etaCellClockLower (i : Fin 120) : ℚ :=
  (etaCellStationLower i/(283/200)-etaCellGapUpper i)/etaCellHi i

private def etaCellArctanInput (i : Fin 120) : ℚ :=
  min 1 (max 1 (etaCellClockLower i)/(1571/500))

private def etaCellAngleUpper (i : Fin 120) : ℚ :=
  let x := etaCellArctanInput i
  1571/1000-(x-x^3/3+x^5/5-x^7/7)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem etaCell_check (i : Fin 120) :
    0 ≤ etaCellStationLower i ∧ 0 ≤ etaCellClockLower i ∧ 0 ≤ etaCellArctanInput i ∧
      (if i.val < 40 then (3/2)*etaCellAngleUpper i else
        etaCellAngleUpper i+(1/2)*min (etaCellAngleUpper i) (etaCellLogUpper i)) ≤ 153/100 ∧
      (40 ≤ i.val → |etaCellLogUpper i| ≤ 3 ∧
        1/etaCellLo i ≤ (expHornerBound (etaCellLogUpper i)).lower) := by
  revert i
  decide +kernel

theorem log_sqrt_two_bounds :
    (173/500:ℝ) ≤ Real.log (Real.sqrt 2) ∧ Real.log (Real.sqrt 2) ≤ 7/20 := by
  have p : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have e : 2*Real.log (Real.sqrt 2) = Real.log 2 := by
    rw [two_mul,← Real.log_mul p.ne' p.ne',← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have q : Real.exp (173/250) ≤ 2 := by
    have A := (expHornerBound_contains (q := 173/250) (by decide +kernel)).2
    have B : (expHornerBound (173/250)).upper ≤ (2:ℚ) := by decide +kernel
    have C := (Rat.cast_le (K := ℝ)).mpr B
    push_cast at A C
    exact A.trans C
  have r : 2 ≤ Real.exp (7/10) := by
    have A := (expHornerBound_contains (q := 7/10) (by decide +kernel)).1
    have B : (2:ℚ) ≤ (expHornerBound (7/10)).lower := by decide +kernel
    have C := (Rat.cast_le (K := ℝ)).mpr B
    push_cast at A C
    exact C.trans A
  have v := Real.log_le_log (Real.exp_pos _) q
  have w := Real.log_le_log (by norm_num : (0:ℝ) < 2) r
  rw [Real.log_exp] at v w
  constructor <;> linarith only [e,v,w]

private theorem etaCell_clock_lower {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (i : Fin 120) (hlo : (etaCellLo i:ℝ) ≤ a⁻¹) (hhi : a⁻¹ ≤ (etaCellHi i:ℝ)) :
    (etaCellClockLower i:ℝ) ≤ clock a (a/κ^2) := by
  let η := a⁻¹
  let k := Real.sqrt (2:ℝ)
  let y := k*(1+η)/2
  let s := (1+η)^2/2
  let l : ℝ := etaCellLo i
  let u : ℝ := etaCellHi i
  let U : ℝ := etaCellGapUpper i
  let R : ℝ := etaCellStationLower i
  let L := (1-η)*(1-Real.log k)+η*Real.log η
  let H := clock a (a/k^2)
  have ap := zero_lt_one.trans ha
  have ep : 0 < η := inv_pos.mpr ap
  have el : η < 1 := inv_lt_one_of_one_lt₀ ha
  have kp : 0 < k := Real.sqrt_pos.mpr (by norm_num)
  have k₂ : k^2 = 2 := Real.sq_sqrt (by norm_num)
  have kU : k ≤ 283/200 := Real.sqrt_le_iff.mpr (by norm_num)
  have l₀ : 0 ≤ l := by unfold l etaCellLo; positivity
  have up : 0 < u := by unfold u etaCellHi; positivity
  have u₁ : u ≤ 3/5 := by
    unfold u etaCellHi
    push_cast
    have n : ((i.val+1:ℕ):ℝ) ≤ 120 := by exact_mod_cast (show i.val+1 ≤ 120 by omega)
    push_cast at n
    linarith only [n]
  change η ≤ u at hhi
  have y₂ : y^2 = s := by unfold y s; rw [div_pow,mul_pow,k₂]; ring
  have P := exteriorStationPolynomial_le (show 0 ≤ y by unfold y; positivity)
  rw [y₂] at P
  have S : (1+η)^2/2 ≤ (1+u)^2/2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+η ≤ 1+u by linarith only [hhi]) 2) (by norm_num)
  have sU : (1+u)^2/2 ≤ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+u) (show 1+u ≤ 2 by linarith only [u₁]) 2
    linarith only [h]
  have Q := exteriorStationPolynomial_anti
    (show s ∈ Icc (0:ℝ) 2 from ⟨by unfold s; positivity,S.trans sU⟩)
    (show (1+u)^2/2 ∈ Icc (0:ℝ) 2 from ⟨by positivity,sU⟩) S
  have R₀ : R ≤ exteriorStationaryValue a k := by
    have e : R = exteriorStationPolynomial ((1+u)^2/2) := by
      unfold R etaCellStationLower u exteriorStationPolynomial
      push_cast
      ring
    rw [e]
    apply Q.trans
    unfold exteriorStationaryValue exteriorStation
    refine P.trans_eq ?_
    change 2*Real.cosh (Real.arsinh y)-2*y*Real.arsinh y =
      2*Real.cosh (Real.arsinh y)-k*(1+η)*Real.arsinh y
    unfold y
    ring
  have Rn : 0 ≤ R := by
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr (etaCell_check i).1
  have D : Real.log η ≤ logOneSubPolynomial (1-u) := by
    apply (Real.log_le_log ep hhi).trans
    have K := log_one_sub_le_polynomial (show 0 ≤ 1-u by linarith only [u₁]) (show 1-u < 1 by linarith only [up])
    rwa [sub_sub_cancel] at K
  have Lu : L ≤ U := by
    have q : η*Real.log η ≤ l*logOneSubPolynomial (1-u) :=
      (mul_le_mul_of_nonpos_right hlo (Real.log_nonpos ep.le el.le)).trans
        (mul_le_mul_of_nonneg_left D l₀)
    have v : (1-η)*(1-Real.log k) ≤ (1-l)*(327/500) := by
      have e := mul_le_mul_of_nonneg_left
        (show 1-Real.log k ≤ 327/500 by have p := log_sqrt_two_bounds.1; linarith only [p]) (sub_nonneg.mpr el.le)
      exact e.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hlo 1) (by norm_num))
    have f : U = (1-l)*(327/500)+l*logOneSubPolynomial (1-u) := by
      unfold U etaCellGapUpper l u logOneSubPolynomial
      push_cast
      ring
    rw [f]
    exact add_le_add v q
  have lower : R/(283/200)-U ≤ exteriorStationaryValue a k/k-L :=
    sub_le_sub ((div_le_div_of_nonneg_left Rn kp kU).trans (div_le_div_of_nonneg_right R₀ kp.le)) Lu
  have N : 0 ≤ R/(283/200)-U := by
    have c : (0:ℚ) ≤ etaCellClockLower i := (etaCell_check i).2.1
    have e : 0 ≤ (etaCellClockLower i:ℝ) := by exact_mod_cast c
    unfold etaCellClockLower at e
    push_cast at e
    change 0 ≤ (R/(283/200)-U)/u at e
    have z := mul_nonneg e up.le
    rwa [div_mul_cancel₀ _ up.ne'] at z
  have K : (exteriorStationaryValue a k/k-L)/η = H := by
    have eq := exteriorStationaryValue_eq_clock ha kp
    have g : exteriorVelocityGap a k = k*L := by
      unfold exteriorVelocityGap L
      rw [show Real.log η = -Real.log a from Real.log_inv a]
      ring
    rw [g] at eq
    apply (div_eq_iff ep.ne').mpr
    field_simp [kp.ne']
    unfold H η
    linear_combination eq
  have E : (etaCellClockLower i:ℝ) ≤ H := by
    unfold etaCellClockLower
    push_cast
    change (R/(283/200)-U)/u ≤ H
    rw [← K]
    exact (div_le_div_of_nonneg_left N ep hhi).trans (div_le_div_of_nonneg_right lower ep.le)
  have v : a/k^2 ≤ a/κ^2 := div_le_div_of_nonneg_left ap.le (pow_pos hk _) (k₂.symm ▸ hk₂)
  exact E.trans ((clock_strictMono ap).monotoneOn (div_pos ap (pow_pos kp _)) (div_pos ap (pow_pos hk _)) v)

private theorem arctan_clock_upper {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hxh : x*(1571/500) ≤ h) :
    Real.arctan (Real.pi/h) ≤ 1571/1000-arctanPolynomial x := by
  have P : Real.pi ≤ 1571/500 := by linarith only [Real.pi_lt_d4]
  have X : x ≤ h/Real.pi := (le_div_iff₀ Real.pi_pos).mpr
    ((mul_le_mul_of_nonneg_left P hx).trans hxh)
  have H := (arctanPolynomial_le hx).trans (Real.arctan_le_arctan_iff.mpr X)
  rw [← inv_div,Real.arctan_inv_of_pos (div_pos hh Real.pi_pos)]
  linarith only [P,H]

private theorem cast_eta_min (x y : ℚ) : (↑(min x y):ℝ) = min (x:ℝ) (y:ℝ) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (show (x:ℝ) ≤ y by exact_mod_cast h)]
  · rw [min_eq_right h,min_eq_right (show (y:ℝ) ≤ x by exact_mod_cast h)]

theorem exterior_angle_clock_bound {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2)
    (hh : 1 ≤ clock a (a/κ^2)) :
    let δ := Real.arctan (Real.pi/clock a (a/κ^2))
    δ+(1/2)*min δ (-Real.log a⁻¹) ≤ 153/100 := by
  let η := a⁻¹
  let h := clock a (a/κ^2)
  let δ := Real.arctan (Real.pi/h)
  have hp : 0 < h := zero_lt_one.trans_le hh
  have ep : 0 < η := inv_pos.mpr (zero_lt_one.trans ha)
  change δ+(1/2)*min δ (-Real.log η) ≤ _
  by_cases e : 3/5 ≤ η
  · have D : δ ≤ 158/125 := by
      have H := arctan_clock_upper hp (show 0 ≤ (500/1571:ℝ) by norm_num)
        (show (500/1571:ℝ)*(1571/500) ≤ h by norm_num; exact hh)
      apply H.trans
      norm_num [arctanPolynomial]
    have L : -Real.log η ≤ 64/125 := by
      have A := (expHornerBound_contains (q := 64/125) (by decide +kernel)).1
      have B : (5/3:ℚ) ≤ (expHornerBound (64/125)).lower := by decide +kernel
      have C := (Rat.cast_le (K := ℝ)).mpr B
      push_cast at A C
      have v : η⁻¹ ≤ Real.exp (64/125) := by
        apply (inv_anti₀ (show (0:ℝ) < 3/5 by norm_num) e).trans
        convert C.trans A using 1 <;> norm_num
      have p := Real.log_le_log (inv_pos.mpr ep) v
      rwa [Real.log_inv,Real.log_exp] at p
    linarith only [D,(min_le_right δ (-Real.log η)).trans L]
  · have e₁ : η < 3/5 := lt_of_not_ge e
    let n := ⌊200*η⌋₊
    have lo : (n:ℝ) ≤ 200*η := Nat.floor_le (by positivity)
    have hi : 200*η ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have n₀ : n < 120 := by exact_mod_cast (show (n:ℝ) < 120 by linarith only [lo,e₁])
    let i : Fin 120 := ⟨n,n₀⟩
    have L : (etaCellLo i:ℝ) ≤ η := by
      unfold etaCellLo
      push_cast
      change (n:ℝ)/200 ≤ η
      linarith only [lo]
    have U : η ≤ (etaCellHi i:ℝ) := by
      unfold etaCellHi
      push_cast
      change η ≤ ((n:ℝ)+1)/200
      linarith only [hi]
    have H := etaCell_clock_lower ha hk hk₂ i L U
    obtain ⟨_,_,xp,T,Z⟩ := etaCell_check i
    have X : (etaCellArctanInput i:ℝ)*(1571/500) ≤ h := by
      have v : (etaCellArctanInput i:ℝ) ≤ max 1 (etaCellClockLower i:ℝ)/(1571/500) := by
        have p : etaCellArctanInput i ≤ max 1 (etaCellClockLower i)/(1571/500) := min_le_right _ _
        have a := (Rat.cast_le (K := ℝ)).mpr p
        push_cast at a
        norm_num at a
        exact a
      have w := (le_div_iff₀ (show (0:ℝ) < 1571/500 by norm_num)).mp v
      have q : max 1 (etaCellClockLower i:ℝ) ≤ h := max_le hh H
      exact w.trans q
    have E : δ ≤ (etaCellAngleUpper i:ℝ) := by
      have A := arctan_clock_upper hp (show 0 ≤ (etaCellArctanInput i:ℝ) by exact_mod_cast xp) X
      unfold etaCellAngleUpper
      unfold arctanPolynomial at A
      push_cast
      exact A
    by_cases w : i.val < 40
    · rw [ite_eq_left w] at T
      have t : (3/2)*(etaCellAngleUpper i:ℝ) ≤ 153/100 := by
        have v := (Rat.cast_le (K := ℝ)).mpr T
        push_cast at v
        norm_num at v
        exact v
      linarith only [E,t,min_le_left δ (-Real.log η)]
    · rw [ite_eq_right w] at T
      have wp := le_of_not_gt w
      have ⟨p,q⟩ := Z wp
      have q₀ := (expHornerBound_contains (q := etaCellLogUpper i) p).1
      have q₁ : ((etaCellLo i:ℝ))⁻¹ ≤ ((expHornerBound (etaCellLogUpper i)).lower:ℝ) := by
        have R := (Rat.cast_le (K := ℝ)).mpr q
        simpa only [Rat.cast_div,Rat.cast_one,one_div,Rat.cast_inv] using R
      have lp : 0 < (etaCellLo i:ℝ) := by
        unfold etaCellLo
        push_cast
        have v : (0:ℝ) < i.val := by exact_mod_cast (show 0 < i.val by omega)
        positivity
      have g : η⁻¹ ≤ Real.exp (etaCellLogUpper i:ℝ) := (inv_anti₀ lp L).trans (q₁.trans q₀)
      have d : -Real.log η ≤ (etaCellLogUpper i:ℝ) := by
        have p := Real.log_le_log (inv_pos.mpr ep) g
        rwa [Real.log_inv,Real.log_exp] at p
      have t : (etaCellAngleUpper i:ℝ)+(1/2)*min (etaCellAngleUpper i:ℝ) (etaCellLogUpper i:ℝ) ≤ 153/100 := by
        have v := (Rat.cast_le (K := ℝ)).mpr T
        simp only [cast_eta_min,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] at v
        norm_num at v
        exact v
      have r := min_le_min E d
      linarith only [E,r,t]

end GLZ.WaveNodes
