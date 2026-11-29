module

public import GLZ.NegativeExteriorReflection
public import GLZ.BarnesSaddleIntegral

/-! The two reflected real Gamma branches have the same shifted
hyperbolic action. Their constant rates are positive in the exterior range. -/

@[expose] public section

namespace GLZ.WaveNodes

open Real Set GLZ.NegativeClock GLZ.PositivePhase

theorem realReflectionPhase_eq_stationary (A B b x : ℝ) :
    let K := (A+B)*b
    let u := barnesCenter K 1
    realReflectionPhase A B b (-(u+x)) =
      barnesCurvature K 1-K*u+reflectionClock A B b+barnesAction K 1 x := by
  let K := (A+B)*b
  let u := barnesCenter K 1
  have s : 2*Real.sinh u = K := by
    unfold u barnesCenter
    rw [Real.sinh_arsinh,mul_one]
    ring
  have c : 2*Real.cosh u = barnesCurvature K 1 := by
    simpa only [mul_one] using barnesCenter_cosh K zero_lt_one
  have ν : 2*reflectionNu A B b = K := by unfold reflectionNu K; ring
  change realReflectionPhase A B b (-(u+x)) =
      barnesCurvature K 1-K*u+reflectionClock A B b+barnesAction K 1 x
  unfold realReflectionPhase barnesAction
  rw [Real.cosh_neg,Real.cosh_add,ν]
  linear_combination (Real.cosh x)*c+(Real.sinh x)*s

theorem exteriorVelocityGap_reciprocal {a κ : ℝ} (ha : 0 < a) (hk : 0 < κ) :
    exteriorVelocityGap a⁻¹ (κ*a⁻¹) = -exteriorVelocityGap a κ := by
  unfold exteriorVelocityGap
  rw [inv_inv,Real.log_mul hk.ne' (inv_ne_zero ha.ne'),Real.log_inv]
  field_simp [ha.ne'] <;> ring

theorem exteriorStationaryValue_plus_gap {a κ : ℝ} (ha : 0 < a) (hk : 0 < κ) :
    exteriorStationaryValue a κ+exteriorVelocityGap a κ = κ*clock a⁻¹ (a/κ^2) := by
  have b := inv_pos.mpr ha
  have p := mul_pos hk b
  have Q : (κ*a⁻¹)*(1+(a⁻¹)⁻¹) = κ*(1+a⁻¹) := by
    rw [inv_inv]; field_simp [ha.ne'] <;> ring
  have S : exteriorStationaryValue a⁻¹ (κ*a⁻¹) = exteriorStationaryValue a κ := by
    unfold exteriorStationaryValue exteriorStation
    simp only [Q]
  have R : a⁻¹/(κ*a⁻¹)^2 = a/κ^2 := by field_simp [ha.ne',hk.ne'] <;> ring
  have L := exteriorStationaryValue_eq_clock_of_pos b p
  rw [S,exteriorVelocityGap_reciprocal ha hk,sub_neg_eq_add,R,inv_inv] at L
  calc
    _ = (κ*a⁻¹*a)*clock a⁻¹ (a/κ^2) := by simpa only [mul_assoc] using L
    _ = _ := by rw [mul_assoc κ (a⁻¹) a,inv_mul_cancel₀ ha.ne',mul_one]

private theorem cosh_arsinh_lower {y : ℝ} (hy : 0 ≤ y) :
    2-y^2 ≤ 2*Real.cosh (Real.arsinh y)-2*y*Real.arsinh y := by
  let F (v : ℝ) := 2*Real.cosh (Real.arsinh v)-2*v*Real.arsinh v-2+v^2
  have d (v : ℝ) : HasDerivAt F (2*(v-Real.arsinh v)) v := by
    have H := Real.hasDerivAt_arsinh v
    have D := (((((Real.hasDerivAt_cosh (Real.arsinh v)).comp v H).const_mul 2).sub
      (((hasDerivAt_id v).const_mul 2).mul H)).sub_const 2).add ((hasDerivAt_id v).pow 2)
    change HasDerivAt F _ v at D
    convert D using 1
    simp only [Real.sinh_arsinh,id_eq,mul_one,Nat.cast_ofNat,show (2-1:ℕ) = 1 by decide,pow_one]
    ring
  have R : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun v _ => (d v).continuousAt.continuousWithinAt)
      (fun v _ => (d v).differentiableAt.differentiableWithinAt)
    intro v hv
    have q : v ≤ Real.sinh v := Real.self_le_sinh_iff.mpr (interior_subset hv)
    have a : Real.arsinh v ≤ v := Real.sinh_le_sinh.mp (by rwa [Real.sinh_arsinh])
    rw [(d v).deriv]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr a)
  have e := R (show (0:ℝ) ∈ Ici 0 from le_rfl) (show y ∈ Ici (0:ℝ) from hy) hy
  have z : F 0 = 0 := by simp [F]
  rw [z] at e
  unfold F at e
  linarith only [e]

theorem exterior_slow_rate_pos {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) (hk₂ : κ^2 ≤ 2) :
    0 < exteriorStationaryValue a κ+exteriorVelocityGap a κ := by
  let η := a⁻¹
  let y := κ*(1+η)/2
  have ap := zero_lt_one.trans ha
  have ep : 0 < η := inv_pos.mpr ap
  have el : η < 1 := inv_lt_one_of_one_lt₀ ha
  have yp : 0 ≤ y := by unfold y; positivity
  have B : exteriorStationaryValue a κ ≥ 2-y^2 := by
    unfold exteriorStationaryValue exteriorStation
    change 2*Real.cosh (Real.arsinh y)-(κ*(1+a⁻¹))*Real.arsinh y ≥ _
    rw [show κ*(1+a⁻¹) = 2*y by unfold y η; ring]
    exact cosh_arsinh_lower yp
  have y₂ : y^2 ≤ (1+η)^2/2 := by
    unfold y
    rw [div_pow,mul_pow]
    have H := mul_le_mul_of_nonneg_right hk₂ (sq_nonneg (1+η))
    linarith only [H]
  have e₀ : η-1 ≤ η*Real.log η := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ep)
    rw [Real.log_inv] at h
    have H := mul_le_mul_of_nonneg_left h ep.le
    rw [mul_sub,mul_inv_cancel₀ ep.ne',mul_one] at H
    linarith only [H]
  have K : -(1-η)*(κ*Real.log κ) ≤ exteriorVelocityGap a κ := by
    unfold exteriorVelocityGap
    change _ ≤ κ*((1-η)*(1-Real.log κ)-η*Real.log a)
    have e : Real.log η = -Real.log a := Real.log_inv a
    rw [show (1-η)*(1-Real.log κ)-η*Real.log a =
      (1-η)*(1-Real.log κ)+η*Real.log η by rw [e]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left e₀ hk.le]
  have κlog : κ*Real.log κ ≤ 1 := by
    have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk) hk.le
    have z : κ ≤ 3/2 := (sq_le_sq₀ hk.le (by norm_num)).mp (hk₂.trans (by norm_num))
    have e := mul_le_mul_of_nonneg_left (show κ-1 ≤ 1/2 by linarith only [z]) hk.le
    linarith only [l,e,z]
  have H : -(1-η) ≤ exteriorVelocityGap a κ := by
    have E := neg_le_neg (mul_le_mul_of_nonneg_left κlog (sub_nonneg.mpr el.le))
    rw [mul_one,← neg_mul] at E
    exact E.trans K
  have J : (1/2:ℝ)*(1-η)*(1+η) ≤ exteriorStationaryValue a κ-(1-η) := by
    nlinarith only [B,y₂]
  have jp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 1/2) (sub_pos.mpr el))
    (add_pos_of_pos_of_nonneg one_pos ep.le)
  linarith only [H,J,jp]

end GLZ.WaveNodes
