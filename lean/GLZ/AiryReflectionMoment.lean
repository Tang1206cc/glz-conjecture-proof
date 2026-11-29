module

public import GLZ.PositiveReflectionMoment
public import GLZ.GammaRadialScale
public import GLZ.GammaWeightAverages
public import GLZ.AiryReflectionRatio
import Mathlib.Analysis.Real.Pi.Bounds

/-! After rotation the reflected branch uses a real Gamma rate larger
than the principal rate. Its normalized mass is exponentially small. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set MeasureTheory GLZ.GammaExpectation

theorem airy_reflected_branch_le {A B b γ : ℝ} {N : ℕ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b) (hN : 400 ≤ N)
    (hν : reflectionNu A B b ∈ Ico (9/10:ℝ) 1)
    (hW : reflectionClock A B b ≤ 727/1000)
    (hg : 0 < γ) (hg₁ : γ ≤ 1)
    (hc : γ^3 = reflectionClock A B b/((N:ℝ)+1))
    (hr : Real.sqrt 2*reflectionClock A B b/reflectionTiltRate A B b ≤ 3/10) :
    let W := reflectionClock A B b
    let t₀ := ((N:ℝ)+1)/W
    ‖brokenBranchMoment A B b (reflectionShift A b) N 1‖ ≤
      (1/1000)*radialMass N W*gammaWeight (A*b) (B*b) t₀*(Real.pi*γ) := by
  let a := A*b
  let b₀ := B*b
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let K := reflectionTiltRate A B b
  let m := (N:ℝ)+1
  let t₀ := m/W
  let t₁ := m/K
  let w := gammaWeight a b₀
  have mL : 401 ≤ m := by
    have n : (400:ℝ) ≤ N := by exact_mod_cast hN
    unfold m
    linarith only [n]
  have mp : 0 < m := by linarith
  have bP : 0 < b₀ := mul_pos hB hb
  have ba : b₀ ≤ a := mul_le_mul_of_nonneg_right hAB.le hb.le
  have Wp : 0 < W := reflectionClock_pos hB hAB hb hν.2.le
  have K₀ : K = W+Real.pi*ν := rfl
  have WK : W ≤ K := by rw [K₀]; exact le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le (by linarith only [hν.1]))
  have Kp : 0 < K := Wp.trans_le WK
  have KU : K ≤ 5 := by
    rw [K₀]
    have p := mul_le_of_le_one_right Real.pi_pos.le hν.2.le
    linarith only [p,hW,Real.pi_lt_four]
  have KL : Real.sqrt 2 ≤ K := by
    have s : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have p := mul_le_mul Real.pi_gt_three.le hν.1 (by norm_num) Real.pi_pos.le
    rw [K₀]
    linarith only [s,p,Wp]
  have tp : 0 < t₀ := div_pos mp Wp
  have t₁p : 0 < t₁ := div_pos mp Kp
  have w₀ : 0 < w t₀ := by unfold w gammaWeight; positivity
  have w₁ : 0 < w t₁ := by unfold w gammaWeight; positivity
  have wcmp : w t₁ ≤ w t₀ := by
    have h := (gammaWeight_ratio_bounds bP ba tp (div_pos Wp Kp)).2
    have s : Real.sqrt (W/K) ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr
      (by norm_num; exact (div_le_one Kp).mpr WK)
    change w (t₀*(W/K))/w t₀ ≤ max 1 (Real.sqrt (W/K)) at h
    rw [max_eq_left s,show t₀*(W/K) = t₁ by unfold t₀ t₁; field_simp [Wp.ne',Kp.ne']] at h
    exact (div_le_one w₀).mp h
  let F (t : ℝ) := 3*w t*(3+3/t+1/(2*ν*t))
  let f (u : ℝ) := F (t₁*u)/w t₁
  let V (u : ℝ) := gammaWeightRatio a b₀ t₁ u*u^(0:ℝ)
  let U (u : ℝ) := gammaWeightRatio a b₀ t₁ u*u^(-1:ℝ)
  let G (u : ℝ) := 9*V u+(12*(K/m))*U u
  obtain ⟨iV,v⟩ : UnitIntegrable m V ∧ unitAverage m V ≤ 103/50 :=
    weightedUnitPower bP ba t₁p mL (show (0:ℝ) ∈ Icc (-3:ℝ) (3/2) by norm_num)
  obtain ⟨iU,u⟩ : UnitIntegrable m U ∧ unitAverage m U ≤ 103/50 :=
    weightedUnitPower bP ba t₁p mL (show (-1:ℝ) ∈ Icc (-3:ℝ) (3/2) by norm_num)
  have iG : UnitIntegrable m G := (iV.const_mul _).add (iU.const_mul _)
  have h (z : ℝ) (hz : 0 < z) : |f z| ≤ G z := by
    have tP : 0 < t₁*z := mul_pos t₁p hz
    have n : 1 ≤ 2*ν := by linarith only [hν.1]
    have R : 1/(2*ν*(t₁*z)) ≤ 1/(t₁*z) := by
      apply one_div_le_one_div_of_le tP
      exact le_mul_of_one_le_left tP.le n
    have zI : 1/(t₁*z) = (K/m)*z^(-1:ℝ) := by
      rw [Real.rpow_neg_one]
      unfold t₁
      field_simp [mp.ne',Kp.ne',hz.ne'] <;> ring
    have F₀ : 0 ≤ F (t₁*z) := by
      unfold F w gammaWeight
      positivity
    unfold f
    rw [abs_of_nonneg (div_nonneg F₀ w₁.le)]
    unfold F G V U gammaWeightRatio
    rw [Real.rpow_zero, mul_one,show
      3*w (t₁*z)*(3+3/(t₁*z)+1/(2*ν*(t₁*z)))/w t₁ =
        (w (t₁*z)/w t₁)*(3*(3+3/(t₁*z)+1/(2*ν*(t₁*z)))) by ring]
    have p : 3*(3+3/(t₁*z)+1/(2*ν*(t₁*z))) ≤ 9+12*(K/m)*z^(-1:ℝ) := by
      rw [mul_assoc (12:ℝ),← zI]
      rw [show 3/(t₁*z) = 3*(1/(t₁*z)) by ring]
      linarith only [R]
    exact (mul_le_mul_of_nonneg_left p (div_nonneg (by unfold w gammaWeight; positivity) w₁.le)).trans_eq
      (by change _ = 9*(w (t₁*z)/w t₁)+(12*(K/m))*((w (t₁*z)/w t₁)*z^(-1:ℝ)); ring)
  have fC : ContinuousOn f (Ioi 0) := by
    have C := continuousOn_gammaWeightRatio (bP.trans_le ba) bP t₁p
    have E : f = fun z => gammaWeightRatio a b₀ t₁ z*(3*(3+3/(t₁*z)+1/(2*ν*(t₁*z)))) := by
      funext z
      unfold f F gammaWeightRatio
      change _ = (w (t₁*z)/w t₁)*_
      ring
    rw [E]
    apply C.mul
    have n : 0 < ν := by linarith only [hν.1]
    have d₁ (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) : t₁*z ≠ 0 := (mul_pos t₁p hz).ne'
    have d₂ (z : ℝ) (hz : z ∈ Ioi (0:ℝ)) : 2*ν*(t₁*z) ≠ 0 :=
      (mul_pos (by positivity) (mul_pos t₁p hz)).ne'
    fun_prop (disch := assumption)
  have if₀ : UnitIntegrable m f := UnitIntegrable.of_bound mp fC iG h
  have Gbound : unitAverage m G ≤ 21 := by
    unfold G
    rw [unitAverage_add (iV.const_mul _) (iU.const_mul _),unitAverage_const_mul,unitAverage_const_mul]
    have Kmg : K/m ≤ 5/401 :=
      (div_le_div_of_nonneg_right KU mp.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) mL)
    have P := mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 9)
    have Q := (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 12*(K/m))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Kmg (by norm_num : (0:ℝ) ≤ 12))
        (by norm_num : (0:ℝ) ≤ 103/50))
    linarith only [P,Q]
  have fb : unitAverage m f ≤ 21 :=
    (le_abs_self _).trans ((abs_unitAverage_le mp iG h).trans Gbound)
  have E (z : ℝ) : F (z/K) = w t₁*f (z/m) := by
    unfold f
    rw [show t₁*(z/m) = z/K by unfold t₁; field_simp [mp.ne',Kp.ne'] <;> ring]
    exact (mul_div_cancel₀ _ w₁.ne').symm
  have i : IntegrableOn (fun z => density m z*F (z/K)) (Ioi 0) := by
    have I : IntegrableOn (fun z => density m z*f (z/m)) (Ioi 0) := if₀
    apply (I.const_mul (w t₁)).congr
    exact Filter.Eventually.of_forall (fun z => by
      change w t₁*(density m z*f (z/m)) = density m z*F (z/K)
      rw [E]
      ring)
  have ID : reflectedMomentMajorant A B b N = fun t => (t^N*Real.exp (-K*t))*F t := by
    funext t
    unfold reflectedMomentMajorant tiltRadialMajorant F
    change 3*(t^N*w t)*Real.exp (-K*t)*(3+3/t+1/(2*ν*t)) = _
    ring
  have iM : IntegrableOn (reflectedMomentMajorant A B b N) (Ioi 0) :=
    ID.symm ▸ integrableOn_radial_of_unit Kp N F i
  have ML : (∫ t in Ioi (0:ℝ), reflectedMomentMajorant A B b N t) =
      radialMass N K*w t₁*unitAverage m f := by
    rw [ID,integral_radial_eq Kp N F]
    change radialMass N K*(∫ z in Ioi (0:ℝ), density m z*F (z/K)) = _
    have H (z : ℝ) : density m z*F (z/K) = w t₁*(density m z*f (z/m)) := by
      rw [E]
      ring
    simp_rw [H]
    rw [integral_const_mul]
    unfold unitAverage
    ring
  have P := norm_reflectedBranch_le_radial hB hAB hb hν.2 (by omega : 2 ≤ N) iM
  rw [ML] at P
  have T : (Real.sqrt 2)^(N+1)*radialMass N K =
      radialMass N W*(Real.sqrt 2*W/K)^(N+1) := by
    unfold radialMass
    rw [div_pow,mul_pow]
    field_simp [pow_ne_zero _ Wp.ne',pow_ne_zero _ Kp.ne'] <;> ring
  have ratio := airy_reflection_ratio_small hN Wp KL hg hg₁ hc hr
  have L := (div_le_iff₀ (mul_pos Real.pi_pos hg)).mp ratio
  calc
    _ ≤ (Real.sqrt 2)^(N+1)*(radialMass N K*w t₁*unitAverage m f) := P
    _ ≤ (Real.sqrt 2)^(N+1)*(radialMass N K*w t₀*21) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.sqrt_nonneg _) _)
      exact (mul_le_mul_of_nonneg_left fb (mul_nonneg (radialMass_pos N Kp).le w₁.le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wcmp (radialMass_pos N Kp).le) (by norm_num))
    _ = (radialMass N W*w t₀)*(21*(Real.sqrt 2*W/K)^(N+1)) := by
      linear_combination (w t₀*21)*T
    _ ≤ (radialMass N W*w t₀)*((1/1000)*(Real.pi*γ)) :=
      mul_le_mul_of_nonneg_left L (mul_nonneg (radialMass_pos N Wp).le w₀.le)
    _ = _ := by change _ = (1/1000)*radialMass N W*w t₀*(Real.pi*γ); ring

end GLZ.PositivePhase

