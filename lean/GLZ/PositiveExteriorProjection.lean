module

public import GLZ.PositiveAnalyticMoment
public import GLZ.PositiveCoordinates
public import GLZ.ExteriorDomain
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The exact exterior identity extends over the whole oscillatory
interval by real analyticity, with the parity projection kept explicit. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Filter GLZ.ExteriorGamma
open scoped Topology

noncomputable def normalizedExteriorPencil (N : ℕ) (c b : ℝ) : ℝ :=
  (pencil N c).eval (c/b^2)/((b^2/c)^2*(c/b^2-1)^(2*N+1))

private theorem reflection_parity (d e : ℕ) :
    I^e*(-I)^(2*d+e+1) = (((-1:ℝ)^d:ℝ):ℂ)*(-I) := by
  calc
    _ = ((-I)^2)^d*(I*(-I))^e*(-I) := by
      rw [mul_pow,pow_add,pow_add,pow_mul]
      ring
    _ = _ := by
      rw [show I*(-I) = 1 by rw [mul_neg,← pow_two,I_sq,neg_neg],
        one_pow,mul_one,neg_sq,I_sq,ofReal_pow,ofReal_neg,ofReal_one]

theorem pencil_eq_broken_projection_exterior {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hx : b^2 < a/(a-1)^2) (d : ℕ) {e : ℕ} (he : e ≤ 1) (hN : 2 ≤ 2*d+e)
    (hQ : kernelRate (a-1) (1-a⁻¹) (2*b) < 1)
    (hν : reflectionNu (a-1) (1-a⁻¹) b < 1/4) :
    let c := a/(a-1)^2
    let A := a-1
    let B := 1-a⁻¹
    let N := 2*d+e
    normalizedExteriorPencil N c b =
      b^N*reflectionConstant A B b*(brokenContourMoment A B b N 1).im := by
  let A := a-1
  let B := 1-a⁻¹
  let c := a/(a-1)^2
  let N := 2*d+e
  let T := brokenContourMoment A B b N 1
  let f := reflectionConstant A B b
  obtain ⟨B₀,BA⟩ := reflection_parameters_ordered ha
  have M := reflectedMoment_eq_broken_exterior B₀ BA hb hN hν
  have H := pencil_eq_reflection_projection ha hb hx d he (by omega) hQ
  change normalizedExteriorPencil N c b =
    ((-1:ℝ)^d*b^N*f)*(I^e*reflectedMoment A B b N).re at H
  change reflectedMoment A B b N = (-I)^(N+1)*T at M
  rw [M,← mul_assoc,show I^e*(-I)^(N+1) = (((-1:ℝ)^d:ℝ):ℂ)*(-I) from reflection_parity d e] at H
  have project (k : ℝ) (z : ℂ) : (((k:ℂ)*(-I))*z).re = k*z.im := by
    rw [mul_assoc,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    simp [mul_re]
  rw [project] at H
  have E : ((-1:ℝ)^d)*((-1:ℝ)^d) = 1 := by rw [← mul_pow]; norm_num
  change normalizedExteriorPencil N c b = b^N*f*T.im
  rw [H]
  calc
    _ = (((-1:ℝ)^d)*((-1:ℝ)^d))*(b^N*f*T.im) := by ring
    _ = _ := by rw [E,one_mul]

theorem exterior_point_beyond_turn {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hν : reflectionNu (a-1) (1-a⁻¹) b < 1) :
    let c := a/(a-1)^2
    turn c < c/b^2 := by
  let c := a/(a-1)^2
  have cp : 0 < c := div_pos (by linarith) (pow_pos (sub_pos.mpr ha) _)
  have x : 0 < c/b^2 := div_pos cp (pow_pos hb _)
  have hp : 0 < reflectionNu (a-1) (1-a⁻¹) b := by
    have ⟨Bp,BA⟩ := reflection_parameters_ordered ha
    unfold reflectionNu
    positivity
  have h := pow_lt_pow_left₀ hν hp.le (by decide : (2:ℕ) ≠ 0)
  change turn c < c/b^2
  rw [reflectionNu_sq ha hb,one_pow] at h
  exact (div_lt_one x).mp h

private theorem normalizedExteriorPencil_analyticAt {N : ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hx : 1 < c/b^2) : AnalyticAt ℝ (normalizedExteriorPencil N c) b := by
  have X : AnalyticAt ℝ (fun v : ℝ => c/v^2) b :=
    analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero _ hb.ne')
  have Y : AnalyticAt ℝ (fun v : ℝ => v^2/c) b :=
    (analyticAt_id.pow 2).div analyticAt_const hc.ne'
  have P := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (pencil N c)) (c/b^2) (mem_univ _)
  have E : AnalyticAt ℝ (fun v : ℝ => (pencil N c).eval (c/v^2)) b :=
    AnalyticAt.comp (f := fun v : ℝ => c/v^2) (g := fun x : ℝ => (pencil N c).eval x) P X
  have D : AnalyticAt ℝ (fun v : ℝ => (v^2/c)^2*(c/v^2-1)^(2*N+1)) b :=
    (Y.pow 2).mul ((X.sub (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) b)).pow (2*N+1))
  exact E.div D (mul_ne_zero (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hb.ne') hc.ne'))
    (pow_ne_zero _ (sub_pos.mpr hx).ne'))

/-- The exact projection identifies the spectral polynomial over every
point strictly beyond the positive turning point. -/
theorem pencil_eq_broken_projection {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hν : reflectionNu (a-1) (1-a⁻¹) b < 1)
    (d : ℕ) {e : ℕ} (he : e ≤ 1) (hN : 2 ≤ 2*d+e) :
    let c := a/(a-1)^2
    let A := a-1
    let B := 1-a⁻¹
    let N := 2*d+e
    normalizedExteriorPencil N c b =
      b^N*reflectionConstant A B b*(brokenContourMoment A B b N 1).im := by
  let A := a-1
  let B := 1-a⁻¹
  let c := a/(a-1)^2
  let N := 2*d+e
  let v := 2/(A+B)
  let S := Ioo (0:ℝ) v
  have ⟨Bp,BA⟩ := reflection_parameters_ordered ha
  have Ap : 0 < A := Bp.trans BA
  have ab : 0 < A+B := add_pos Ap Bp
  have cp : 0 < c := div_pos (by linarith) (pow_pos (sub_pos.mpr ha) _)
  have vp : 0 < v := div_pos (by norm_num) ab
  have uS {u : ℝ} (hu : u ∈ S) : reflectionNu A B u < 1 := by
    have z := (lt_div_iff₀ ab).mp hu.2
    unfold reflectionNu
    linarith
  have bS : b ∈ S := by
    refine ⟨hb,(lt_div_iff₀ ab).mpr ?_⟩
    unfold reflectionNu at hν
    change b*((a-1)+(1-a⁻¹)) < 2
    linarith
  have point {u : ℝ} (hu : u ∈ S) : 1 < c/u^2 := by
    have tp : 1 < turn c := by unfold turn; exact lt_add_of_pos_right 1 (by positivity)
    exact tp.trans (exterior_point_beyond_turn ha hu.1 (uS hu))
  let F := normalizedExteriorPencil N c
  let G (u : ℝ) := u^N*reflectionConstant A B u*(complexBrokenMoment A B N (u:ℂ)).im
  have fA : AnalyticOnNhd ℝ F S := fun _ hu => normalizedExteriorPencil_analyticAt cp hu.1 (point hu)
  have gA : AnalyticOnNhd ℝ G S := by
    intro u hu
    have A₀ : AnalyticAt ℂ (complexBrokenMoment A B N) (u:ℂ) :=
      complexBrokenMoment_analyticOnNhd Ap Bp hN _ (ofReal_mem_positiveContourDomain Bp BA hu.1 (uS hu))
    have B₀ : AnalyticAt ℝ (reflectionConstant A B) u := by
      have h : AnalyticAt ℝ (fun t : ℝ => Real.pi*Real.sqrt (A*B)*t) u :=
        AnalyticAt.mul analyticAt_const analyticAt_id
      exact h.inv (mul_ne_zero (mul_ne_zero Real.pi_ne_zero
        (Real.sqrt_pos.mpr (mul_pos Ap Bp)).ne') hu.1.ne')
    exact ((analyticAt_id.pow N).mul B₀).mul (AnalyticAt.im_ofReal A₀)
  obtain ⟨ε,ep,rate⟩ := exterior_rate_lt_one_near_zero A B
  let δ := min ε (v/4)
  have dp : 0 < δ := lt_min ep (by positivity)
  have dv : δ < v := (min_le_right _ _).trans_lt (by linarith)
  have mid : δ/2 ∈ Ioo (0:ℝ) δ := ⟨half_pos dp,half_lt_self dp⟩
  have hmid : δ/2 ∈ S := ⟨mid.1,mid.2.trans dv⟩
  have eq : F =ᶠ[𝓝 (δ/2)] G := by
    filter_upwards [isOpen_Ioo.mem_nhds mid] with u hu
    have huS : u ∈ S := ⟨hu.1,hu.2.trans dv⟩
    have near : reflectionNu A B u < 1/4 := by
      have K : u < 2/((A+B)*4) := by
        have h := hu.2.trans_le (min_le_right ε (v/4))
        unfold v at h
        simpa only [div_div] using h
      have h := (lt_div_iff₀ (mul_pos ab (by norm_num))).mp K
      unfold reflectionNu
      linarith
    have x := (lt_div_iff₀ (pow_pos hu.1 2)).mp (point huS)
    simp only [one_mul] at x
    have hQ := rate u hu.1 (hu.2.trans_le (min_le_left _ _))
    have H := pencil_eq_broken_projection_exterior ha hu.1 x d he hN hQ near
    change normalizedExteriorPencil N c u =
      u^N*reflectionConstant A B u*(brokenContourMoment A B u N 1).im at H
    change normalizedExteriorPencil N c u =
      u^N*reflectionConstant A B u*(complexBrokenMoment A B N (u:ℂ)).im
    rw [complexBrokenMoment_real (A := A) (B := B) Bp BA hu.1 (uS huS) hN]
    exact H
  have R := fA.eqOn_of_preconnected_of_eventuallyEq gA (convex_Ioo _ _).isPreconnected hmid eq bS
  change normalizedExteriorPencil N c b =
    b^N*reflectionConstant A B b*(complexBrokenMoment A B N (b:ℂ)).im at R
  rw [complexBrokenMoment_real (A := A) (B := B) Bp BA hb (uS bS) hN] at R
  exact R

end GLZ.PositivePhase
