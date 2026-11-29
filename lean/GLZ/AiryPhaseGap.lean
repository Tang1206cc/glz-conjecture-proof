module

public import GLZ.ReflectionPhase
public import GLZ.AirySeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The fourth Airy probe precedes the first saddle probe at every order
in the infinite range. All estimates on the matching interval are rational. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set

private theorem realPart_le_cube {b : ℝ} (hb : 0 ≤ b) :
    realPart b ≤ 2/3*b^3 := by
  let f := fun t : ℝ => 2/3*t^3-realPart t
  have d (t : ℝ) : HasDerivAt f (2*t*(t-Real.sin t)) t := by
    have q := (((hasDerivAt_id t).pow 3).const_mul (2/3:ℝ)).sub
      (((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).const_mul 2)
    change HasDerivAt f _ t at q
    convert q using 1
    change 2*t*(t-Real.sin t) =
      2/3*(↑(3:ℕ)*t^(3-1)*1)-2*(Real.cos t-(1*Real.cos t+t*(-Real.sin t)))
    ring
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    rw [(d t).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) ht.le)
      (sub_nonneg.mpr (Real.sin_le ht.le))
  have le := mono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show b ∈ Ici 0 from hb) hb
  have e : f 0 = 0 := by simp [f,realPart]
  rw [e] at le
  exact sub_nonneg.mp le

private theorem log_bound {ν : ℝ} (hν : ν ∈ Ioc (0:ℝ) 1) :
    0 ≤ ν*(-Real.log ν) ∧ ν*(-Real.log ν) ≤ 1-ν := by
  refine ⟨mul_nonneg hν.1.le (neg_nonneg.mpr (Real.log_nonpos hν.1.le hν.2)),?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hν.1)
  rw [Real.log_inv] at h
  have q := mul_le_mul_of_nonneg_left h hν.1.le
  simpa only [mul_sub,mul_inv_cancel₀ hν.1.ne',mul_one] using q

theorem width_upper_bounds {A s ν : ℝ} (hA : 0 ≤ A) (ha : A ≤ 614/1000)
    (hs : s ∈ Icc (0:ℝ) 1) (hν : ν ∈ Ioc (0:ℝ) 1) :
    width A s ν ≤ 2 ∧ width A s ν ≤ 614/1000+2*(1-ν) := by
  obtain ⟨p,q⟩ := log_bound hν
  have h : width A s ν ≤ ν*A+2*(1-ν) := by
    have q' := (mul_le_of_le_one_left p hs.2).trans q
    unfold width
    nlinarith only [q']
  constructor
  · have z := mul_le_mul_of_nonneg_left ha hν.1.le
    linarith [hν.1]
  · have z := (mul_le_of_le_one_left hA hν.2).trans ha
    linarith

theorem phase_deficit_le {A s b : ℝ} (hr : 0 < realPart b)
    (hw : 0 < width A s (Real.cos b)) :
    Real.pi/2-phase A s b ≤ realPart b/width A s (Real.cos b) := by
  let z := action A s b
  have R : z.re = realPart b := by simp [z,action]
  have W : z.im = width A s (Real.cos b) := by simp [z,action]
  have hl := Complex.arg_nonneg_iff.mpr (W ▸ hw.le)
  have hu := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (R ▸ hr))
  have E : phase A s b = Real.arctan (width A s (Real.cos b)/realPart b) := by
    change z.arg = _
    rw [← R,← W,← Complex.tan_arg,Real.arctan_tan (by linarith [Real.pi_pos]) hu]
  rw [E,← Real.arctan_inv_of_pos (div_pos hw hr),inv_div]
  exact Real.arctan_le_self (div_nonneg hr.le hw.le)

set_option maxHeartbeats 1200000 in
theorem fourth_airy_phase_gap {N : ℕ} (hN : 400 ≤ N) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) :
    let b := airyAngle (turnIntegral s) s (N+1) ((1843/250:ℝ)^3)
    ((N:ℝ)+1/2)*(Real.pi/2-phase (turnIntegral s) s b) ≤ 13549/1000 := by
  let A := turnIntegral s
  let m : ℝ := N+1
  let u : ℝ := 1843/250
  let b := airyAngle A s m (u^3)
  let v := Real.cos b
  let w := width A s v
  let τ := 2*(1-v)
  have hm : (401:ℝ) ≤ m := by
    have h : (400:ℝ) ≤ N := by exact_mod_cast hN
    linarith [show m = (N:ℝ)+1 from rfl]
  have mp : 0 < m := by linarith
  have up : 0 < u := by norm_num [u]
  have Ap : 0 < A := turnIntegral_pos hs
  have AU : A ≤ 614/1000 := turnIntegral_le_614 hs
  obtain ⟨hb,he⟩ := airyAngle_spec Ap hs.1.le mp (pow_pos up 3)
  change b ∈ Ioo (0:ℝ) (Real.pi/2) at hb
  change airyCube A s m v = u^3 at he
  have hv : v ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩,?_⟩
    have h := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      ⟨hb.1.le,by linarith [hb.2,Real.pi_pos]⟩ hb.1
    simpa only [v,Real.cos_zero] using h
  have wp : 0 < w := width_pos Ap hs.1.le ⟨hv.1,hv.2.le⟩
  have tp : 0 < τ := mul_pos (by norm_num) (sub_pos.mpr hv.2)
  have H : τ^3*m^2 = u^3*w^2 := by
    unfold airyCube at he
    calc
      _ = 8*m^2*(1-v)^3 := by dsimp [τ]; ring
      _ = _ := (div_eq_iff (pow_ne_zero 2 wp.ne')).mp he
  obtain ⟨w₂,wτ⟩ := width_upper_bounds Ap.le AU ⟨hs.1.le,hs.2.le⟩ ⟨hv.1,hv.2.le⟩
  change w ≤ 2 at w₂
  change w ≤ 614/1000+τ at wτ
  have refine_bound {p q : ℝ} (p0 : 0 ≤ p) (wq : w ≤ q) (h : u^3*q^2 < p^3*401^2) :
      τ < p := by
    by_contra! hp
    have L := mul_le_mul (pow_le_pow_left₀ p0 hp 3)
      (pow_le_pow_left₀ (by norm_num) hm 2) (by norm_num) (pow_nonneg tp.le 3)
    have U := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp.le wq 2) (pow_nonneg up.le 3)
    exact (not_lt_of_ge (L.trans (H.le.trans U))) h
  have t₁ : τ < 220/1000 := refine_bound (by norm_num) w₂ (by norm_num [u])
  have t₂ : τ < 123/1000 := refine_bound (by norm_num) (show w ≤ 834/1000 by linarith)
    (by norm_num [u])
  have t₃ : τ < 113/1000 := refine_bound (by norm_num) (show w ≤ 737/1000 by linarith)
    (by norm_num [u])
  have ts : τ = (2*Real.sin (b/2))^2 := by
    unfold τ v
    have e : Real.cos b = 1-2*Real.sin (b/2)^2 :=
      (congrArg Real.cos (show b = 2*(b/2) by ring)).trans (Real.cos_two_mul_eq_one_sub _)
    rw [e]
    ring
  have sb : 0 < Real.sin (b/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2,Real.pi_pos])
  have b34 : b < 17/50 := by
    by_contra! bh
    have Q := Real.monotoneOn_sin
      (show (17/100:ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [hb.2,Real.pi_pos])
      (show b/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [hb.1,hb.2,Real.pi_pos])
      (show (17/100:ℝ) ≤ b/2 by linarith)
    have L := Real.sin_gt_sub_cube (show (0:ℝ) < 17/100 by norm_num)
    have L' : (169/1000:ℝ) ≤ Real.sin (b/2) := by linarith
    have P := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*(169/1000) by norm_num)
      (mul_le_mul_of_nonneg_left L' (by norm_num : (0:ℝ) ≤ 2)) 2
    rw [← ts] at P
    norm_num at P
    linarith
  let d : ℝ := 1-(17/50:ℝ)^2/24
  have dp : 0 < d := by norm_num [d]
  have bs : b ≤ Real.sqrt τ/d := by
    apply (le_div_iff₀ dp).mpr
    have e : Real.sqrt τ = 2*Real.sin (b/2) := by
      rw [ts,Real.sqrt_sq (by positivity)]
    rw [e]
    have H' := Real.sin_gt_sub_cube (show 0 < b/2 by linarith [hb.1])
    have D : d ≤ 1-b^2/24 := by
      have T := pow_le_pow_left₀ hb.1.le b34.le 2
      dsimp [d]
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left D hb.1.le,H']
  have eq : m*τ*Real.sqrt τ = u*Real.sqrt u*w := by
    apply (mul_self_inj_of_nonneg (by positivity) (by positivity)).mp
    calc
      _ = τ^3*m^2 := by
        calc
          _ = (Real.sqrt τ)^2*(τ^2*m^2) := by ring
          _ = _ := by rw [Real.sq_sqrt tp.le]; ring
      _ = u^3*w^2 := H
      _ = _ := by
        calc
          _ = (u^2*w^2)*u := by ring
          _ = (u^2*w^2)*(Real.sqrt u)^2 := by rw [Real.sq_sqrt up.le]
          _ = _ := by ring
  have U : Real.sqrt u ≤ 2716/1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [u]) |>.le
  have R := realPart_pos hb
  have nmp : ((N:ℝ)+1/2) ≤ m := by dsimp [m]; linarith
  have Bw : m*(realPart b/w) ≤ 13549/1000 := by
    have h₁ := mul_le_mul_of_nonneg_left
      ((realPart_le_cube hb.1.le).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1.le bs 3) (by norm_num : (0:ℝ) ≤ 2/3))) mp.le
    have cv : (Real.sqrt τ/d)^3 = (τ*Real.sqrt τ)/d^3 := by
      rw [div_pow,show (Real.sqrt τ)^3 = (Real.sqrt τ)^2*Real.sqrt τ by ring,Real.sq_sqrt tp.le]
    rw [cv] at h₁
    have ev : m*(2/3*(τ*Real.sqrt τ/d^3)) = (2/3/d^3)*(u*Real.sqrt u*w) := by
      calc
        _ = (2/3/d^3)*(m*τ*Real.sqrt τ) := by ring
        _ = _ := by rw [eq]
    rw [ev] at h₁
    rw [← mul_div_assoc]
    apply (div_le_iff₀ wp).mpr
    apply h₁.trans
    have U' : (2/3/d^3)*(u*Real.sqrt u) ≤ 13549/1000 := calc
      _ ≤ (2/3/d^3)*(u*(2716/1000)) := by gcongr
      _ ≤ _ := by norm_num [u,d]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right U' wp.le)
  change ((N:ℝ)+1/2)*(Real.pi/2-phase A s b) ≤ _
  exact (mul_le_mul_of_nonneg_left (phase_deficit_le R wp) (by positivity)).trans
    ((mul_le_mul_of_nonneg_right nmp (div_nonneg R.le wp.le)).trans Bw)

private noncomputable def fixedAiryLevel (j : ℕ) : ℝ :=
  if h : j-1 < 4 then (GLZ.AirySeries.coordinate ⟨j-1,h⟩)^3 else 0

/-- The fixed rational Airy probes require only their strict signs and the
integer saddle signs to give the full positive-axis root count. -/
theorem positive_roots_of_fixed_probe_signs {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c)
    (airy : let s := sigma c; let A := turnIntegral s
      ∀ i : Fin 4, 0 < (-1:ℝ)^(i.val+1)*(pencil N c).eval
        (physical c (airyAngle A s (N+1) ((GLZ.AirySeries.coordinate i)^3))))
    (saddle : let s := sigma c; let A := turnIntegral s
      ∀ j, 5 ≤ j → j < N/2 → 0 < (-1:ℝ)^j*(pencil N c).eval
        (physical c (saddleAngle A s (saddleTarget N j)))) :
    ∃ root : Fin (N/2) → ℝ, Function.Injective root ∧
      ∀ j, turn c < root j ∧ (pencil N c).eval (root j) = 0 := by
  have pos (j : ℕ) (h : 0 < j) (hj : j ≤ 4) : 0 < fixedAiryLevel j := by
    interval_cases j <;> norm_num [fixedAiryLevel,GLZ.AirySeries.coordinate,GLZ.AirySeries.coordinateQ]
  have inc (j : ℕ) (h : 0 < j) (hj : j < 4) : fixedAiryLevel j < fixedAiryLevel (j+1) := by
    interval_cases j <;> norm_num [fixedAiryLevel,GLZ.AirySeries.coordinate,GLZ.AirySeries.coordinateQ]
  have fourth : fixedAiryLevel 4 = (1843/250:ℝ)^3 := by
    norm_num [fixedAiryLevel,GLZ.AirySeries.coordinate,GLZ.AirySeries.coordinateQ]
  refine positive_roots_of_probe_signs (by omega) hc fixedAiryLevel pos inc ?_ ?_ saddle
  · simpa only [fourth] using fourth_airy_phase_gap hN (sigma_mem hc)
  · dsimp only
    intro j h hj
    let i : Fin 4 := ⟨j-1,by omega⟩
    have nb : i.val+1 = j := by dsimp [i]; omega
    have eq : fixedAiryLevel j = (GLZ.AirySeries.coordinate i)^3 := by
      unfold fixedAiryLevel
      rw [dite_eq_left (show j-1 < 4 from i.isLt)]
    rw [eq]
    simpa only [nb] using airy i

end GLZ.PositivePhase
