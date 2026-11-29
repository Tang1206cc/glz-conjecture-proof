module

public import GLZ.NegativeExteriorSaddle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Polynomial bounds for the elementary functions in the exterior
saddle. The inequalities are proved by derivative comparison. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set

noncomputable def arctanPolynomial (x : ℝ) : ℝ := x-x^3/3+x^5/5-x^7/7

theorem arctanPolynomial_le {x : ℝ} (hx : 0 ≤ x) : arctanPolynomial x ≤ Real.arctan x := by
  let F (x : ℝ) := Real.arctan x-arctanPolynomial x
  have d (t : ℝ) : HasDerivAt F (t^8/(1+t^2)) t := by
    have P := hasDerivAt_id t
    have A := (((P.sub ((P.pow 3).div_const 3)).add ((P.pow 5).div_const 5)).sub ((P.pow 7).div_const 7))
    have H := (Real.hasDerivAt_arctan t).sub A
    change HasDerivAt F _ t at H
    convert H using 1
    simp only [id_eq,Nat.cast_ofNat,one_mul]
    field_simp [show 1+t^2 ≠ 0 by positivity]
    ring
  have M : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(d t).deriv]; positivity)
  have q := M (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  have Q : F 0 = 0 := by simp [F,arctanPolynomial]
  rw [Q] at q
  exact sub_nonneg.mp q

noncomputable def logOneSubPolynomial (x : ℝ) : ℝ :=
  -x-x^2/2-x^3/3-x^4/4-x^5/5-x^6/6

theorem log_one_sub_le_polynomial {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.log (1-x) ≤ logOneSubPolynomial x := by
  let F (x : ℝ) := logOneSubPolynomial x-Real.log (1-x)
  have d (t : ℝ) (ht : t < 1) : HasDerivAt F (t^6/(1-t)) t := by
    have P := hasDerivAt_id t
    have A := (((((P.neg.sub ((P.pow 2).div_const 2)).sub ((P.pow 3).div_const 3)).sub
      ((P.pow 4).div_const 4)).sub ((P.pow 5).div_const 5)).sub ((P.pow 6).div_const 6))
    have B := (Real.hasDerivAt_log (sub_pos.mpr ht).ne').comp t ((hasDerivAt_const t (1:ℝ)).sub P)
    have H := A.sub B
    change HasDerivAt F _ t at H
    convert H using 1
    simp only [id_eq,Nat.cast_ofNat,one_mul]
    field_simp [(sub_pos.mpr ht).ne']
    ring
  have M : MonotoneOn F (Ico 0 1) := monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    (fun t ht => (d t ht.2).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht).2).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have H : t ∈ Ico (0:ℝ) 1 := interior_subset ht
      rw [(d t H.2).deriv]
      exact div_nonneg (pow_nonneg H.1 _) (sub_pos.mpr H.2).le)
  have q := M (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) ⟨h0,h1⟩ h0
  have Q : F 0 = 0 := by simp [F,logOneSubPolynomial]
  rw [Q] at q
  exact sub_nonneg.mp q

private theorem sqrt_inv_le_quadratic {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt (1+s))⁻¹ ≤ 1-s/2+(3/8)*s^2 := by
  let P := 1-s/2+(3/8)*s^2
  have p : 0 ≤ P := by unfold P; nlinarith only [sq_nonneg (s-2/3)]
  have r : 0 < Real.sqrt (1+s) := Real.sqrt_pos.mpr (by linarith only [hs])
  have X : 1 ≤ P*Real.sqrt (1+s) := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg p r.le)).mp
    rw [mul_pow,Real.sq_sqrt (by linarith only [hs] : 0 ≤ 1+s)]
    have J : 0 ≤ (5/8:ℝ)-(15/64)*s+(9/64)*s^2 := by
      nlinarith only [sq_nonneg (s-5/6)]
    have Q := mul_nonneg (pow_nonneg hs 3) J
    unfold P
    nlinarith only [Q]
  apply (inv_le_iff_one_le_mul₀ r).mpr
  exact X

private theorem arsinh_le_polynomial {x : ℝ} (hx : 0 ≤ x) :
    Real.arsinh x ≤ x-x^3/6+(3/40)*x^5 := by
  let F (t : ℝ) := t-t^3/6+(3/40)*t^5-Real.arsinh t
  have d (t : ℝ) : HasDerivAt F (1-t^2/2+(3/8)*t^4-(Real.sqrt (1+t^2))⁻¹) t := by
    have P := hasDerivAt_id t
    have H := (((P.sub ((P.pow 3).div_const 6)).add ((P.pow 5).const_mul (3/40))).sub
      (Real.hasDerivAt_arsinh t))
    change HasDerivAt F _ t at H
    convert H using 1
    simp only [id_eq,Nat.cast_ofNat,one_mul]
    ring
  have M : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    (fun t _ => by
      rw [(d t).deriv]
      have p := sqrt_inv_le_quadratic (sq_nonneg t)
      nlinarith only [p])
  have q := M (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  have Q : F 0 = 0 := by simp [F,Real.arsinh_zero]
  rw [Q] at q
  exact sub_nonneg.mp q

noncomputable def exteriorStationPolynomial (s : ℝ) : ℝ := 2-s+s^2/12-s^3/40

theorem exteriorStationPolynomial_le {x : ℝ} (hx : 0 ≤ x) :
    exteriorStationPolynomial (x^2) ≤ 2*Real.cosh (Real.arsinh x)-2*x*Real.arsinh x := by
  let F (t : ℝ) := 2*Real.cosh (Real.arsinh t)-2*t*Real.arsinh t-exteriorStationPolynomial (t^2)
  have d (t : ℝ) : HasDerivAt F (2*(t-t^3/6+(3/40)*t^5-Real.arsinh t)) t := by
    have P := hasDerivAt_id t
    have Q := Real.hasDerivAt_arsinh t
    have R := (((Real.hasDerivAt_cosh (Real.arsinh t)).comp t Q).const_mul 2).sub
      ((P.const_mul 2).mul Q)
    have Y := P.pow 2
    have Z := (((hasDerivAt_const t (2:ℝ)).sub Y).add ((Y.pow 2).div_const 12)).sub ((Y.pow 3).div_const 40)
    have H := R.sub Z
    change HasDerivAt F _ t at H
    convert H using 1
    simp only [id_eq,Pi.pow_apply,Nat.cast_ofNat,Real.sinh_arsinh,show (2-1:ℕ)=1 by decide,pow_one]
    ring
  have M : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(d t).deriv]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (arsinh_le_polynomial (interior_subset ht))))
  have q := M (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx
  have Q : F 0 = 0 := by simp [F,exteriorStationPolynomial,Real.arsinh_zero]
  rw [Q] at q
  exact sub_nonneg.mp q

theorem exteriorStationPolynomial_anti : AntitoneOn exteriorStationPolynomial (Icc (0:ℝ) 2) := by
  have d (t : ℝ) : HasDerivAt exteriorStationPolynomial (-1+t/6-(3/40)*t^2) t := by
    have P := hasDerivAt_id t
    have H := (((hasDerivAt_const t (2:ℝ)).sub P).add ((P.pow 2).div_const 12)).sub ((P.pow 3).div_const 40)
    change HasDerivAt exteriorStationPolynomial _ t at H
    convert H using 1
    simp only [id_eq,Nat.cast_ofNat,one_mul,show (2-1:ℕ)=1 by decide,pow_one]
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(d t).deriv]
  have h : t ≤ 2 := (interior_subset ht).2
  nlinarith only [h,sq_nonneg t]

end GLZ.WaveNodes
