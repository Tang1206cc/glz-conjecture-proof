module

public import GLZ.ExteriorRealAnalytic
public import GLZ.ExteriorDomain
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Continue the exact two-branch exterior formula from small positive
scale to the full positive-rate interval required by the probes. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Set Filter MeasureTheory GLZ.WaveNodes GLZ.NegativeClock GLZ.PositivePhase
open scoped Topology

theorem exteriorRealRates_eq {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ) :
    let A := a-1
    let B := 1-a⁻¹
    let b := κ/A
    realExteriorRate B A b =
      ((κ*a⁻¹:ℝ):ℂ)*((clock a (a/κ^2):ℂ)-(Real.pi:ℂ)*I) ∧
    realExteriorRate A B b =
      ((exteriorStationaryValue a κ+exteriorVelocityGap a κ:ℝ):ℂ)-((Real.pi*κ:ℝ):ℂ)*I := by
  let A := a-1
  let B := 1-a⁻¹
  let b := κ/A
  let K := κ*(1+a⁻¹)
  have ap := zero_lt_one.trans ha
  have An : A ≠ 0 := (sub_pos.mpr ha).ne'
  have eB : B = A*a⁻¹ := by unfold B A; rw [sub_mul,mul_inv_cancel₀ ap.ne',one_mul]
  have eK : (A+B)*b = K := by
    rw [eB]
    unfold b K
    field_simp [An]
  have eA : A*b = κ := by unfold b; field_simp [An]
  have BB : B*b = κ*a⁻¹ := by rw [eB,mul_right_comm,eA]
  have D : reflectionClock A B b = exteriorVelocityGap a κ := exteriorVelocityGap_eq_clock ha hk
  have E : reflectionClock B A b = -exteriorVelocityGap a κ := by
    rw [← D]
    unfold reflectionClock
    ring
  have Q (U V : ℝ) (hK : (U+V)*b = K) :
      realExteriorRate U V b =
        ((exteriorStationaryValue a κ+reflectionClock U V b:ℝ):ℂ)-((Real.pi*U*b:ℝ):ℂ)*I := by
    have H := realReflectionPhase_eq_stationary U V b 0
    dsimp only at H
    rw [add_zero,show barnesAction ((U+V)*b) 1 0 = 0 by simp [barnesAction],add_zero,hK] at H
    have s : barnesCenter K 1 = exteriorStation a κ := by
      unfold K barnesCenter exteriorStation
      ring_nf
    have R : barnesCurvature K 1 = 2*Real.cosh (exteriorStation a κ) := by
      simpa only [mul_one,s] using (barnesCenter_cosh K one_pos).symm
    unfold realExteriorRate
    rw [hK,H,R,s]
    rfl
  constructor
  · rw [Q B A (by rw [add_comm B A,eK]),E,mul_assoc Real.pi B b,BB,← mul_assoc Real.pi κ a⁻¹,← sub_eq_add_neg]
    exact exteriorSaddlePhase_eq_clock ha hk
  · rw [Q A B eK,D,mul_assoc Real.pi A b,eA]

private theorem reflectionConstant_swap (A B b : ℝ) :
    reflectionConstant B A b = reflectionConstant A B b := by simp only [reflectionConstant,mul_comm B A]

theorem pencil_eq_exterior_real_continuation {N : ℕ} (hN : 2 ≤ N) {a κ : ℝ} (ha : 1 < a) (hk : 0 < κ)
    (hk₂ : κ^2 ≤ 2) (hh : 1 ≤ clock a (a/κ^2)) :
    let A := a-1
    let B := 1-a⁻¹
    let c := a/(a-1)^2
    let b := κ/A
    let x := -(c/b^2)
    let y := -(b^2/c)
    (pencil N c).eval x/(y^2*(x-1)^(2*N+1)) =
      b^N*reflectionConstant A B b*
        ((realExteriorMoment A B b N).im+(-1:ℝ)^N*(realExteriorMoment B A b N).im) := by
  let A := a-1
  let B := 1-a⁻¹
  let c := a/(a-1)^2
  let b₀ := κ/A
  let X (b : ℝ) := -(c/b^2)
  let Y (b : ℝ) := -(b^2/c)
  let P (b : ℝ) := (pencil N c).eval (X b)/((Y b)^2*(X b-1)^(2*N+1))
  let Z (b : ℝ) := b^N*reflectionConstant A B b*
    ((complexExteriorMoment A B N (b:ℂ)).im+(-1:ℝ)^N*(complexExteriorMoment B A N (b:ℂ)).im)
  let S := Ioc (0:ℝ) b₀
  have ap := zero_lt_one.trans ha
  have Ap : 0 < A := sub_pos.mpr ha
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have cp : 0 < c := div_pos ap (pow_pos Ap _)
  have b₀p : 0 < b₀ := div_pos hk Ap
  have rate (b : ℝ) (hb : b ∈ S) :
      0 < (realExteriorRate A B b).re ∧ 0 < (realExteriorRate B A b).re := by
    let v := b*A
    have bp : 0 < b := hb.1
    have vp : 0 < v := mul_pos bp Ap
    have vk : v ≤ κ := (le_div_iff₀ Ap).mp hb.2
    have v₂ := pow_le_pow_left₀ vp.le vk 2
    have vb : v/A = b := by unfold v; rw [mul_div_cancel_right₀ _ Ap.ne']
    have Q₀ : 0 < a/κ^2 := div_pos ap (pow_pos hk _)
    have Q₁ : 0 < a/v^2 := div_pos ap (pow_pos vp _)
    have H : a/κ^2 ≤ a/v^2 := div_le_div_of_nonneg_left ap.le (pow_pos vp _) v₂
    have J := hh.trans ((clock_strictMono ap).monotoneOn Q₀ Q₁ H)
    obtain ⟨fast,slow⟩ := exteriorRealRates_eq ha vp
    rw [vb] at fast slow
    change realExteriorRate B A b = _ at fast
    change realExteriorRate A B b = _ at slow
    rw [slow,fast]
    simp only [sub_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero]
    exact ⟨exterior_slow_rate_pos ha vp (v₂.trans hk₂),mul_pos (mul_pos vp (inv_pos.mpr ap))
      (zero_lt_one.trans_le J)⟩
  have aP : AnalyticOnNhd ℝ P S := by
    intro b hb
    have bp : 0 < b := hb.1
    have xb : X b < 0 := neg_neg_of_pos (div_pos cp (pow_pos bp _))
    have yb : Y b < 0 := neg_neg_of_pos (div_pos (pow_pos bp _) cp)
    have AX : AnalyticAt ℝ X b :=
      (analyticAt_const.div (analyticAt_id.pow 2) (pow_pos bp 2).ne').neg
    have AY : AnalyticAt ℝ Y b := ((analyticAt_id.pow 2).div analyticAt_const cp.ne').neg
    have F := (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (pencil N c)) (X b) (mem_univ _)
    have n : X b-1 ≠ 0 := (show X b-1 < 0 by linarith only [xb]).ne
    exact (F.comp AX).div ((AY.pow 2).mul ((AX.sub analyticAt_const).pow _))
      (mul_ne_zero (pow_ne_zero _ yb.ne) (pow_ne_zero _ n))
  have aZ : AnalyticOnNhd ℝ Z S := by
    intro b hb
    have bp : 0 < b := hb.1
    obtain ⟨rs,rf⟩ := rate b hb
    have U := (complexExteriorMoment_analyticAt Ap Bp bp hN rs).im_ofReal
    have V := (complexExteriorMoment_analyticAt Bp Ap bp hN rf).im_ofReal
    have C : AnalyticAt ℝ (reflectionConstant A B) b := by
      unfold reflectionConstant
      exact (analyticAt_const.mul analyticAt_id).inv (by positivity : (Real.pi*Real.sqrt (A*B)*b) ≠ 0)
    exact ((analyticAt_id.pow N).mul C).mul (U.add (analyticAt_const.mul V))
  obtain ⟨ε,εp,E⟩ := exterior_rate_lt_one_near_zero A B
  let L := min b₀ (min ε (Real.sqrt c))
  let v := L/2
  have Lp : 0 < L := lt_min b₀p (lt_min εp (Real.sqrt_pos.mpr cp))
  have vp : 0 < v := half_pos Lp
  have vl : v < L := by unfold v; linarith only [Lp]
  have J : ∀ᶠ b in 𝓝 v, b ∈ Ioo (0:ℝ) L := isOpen_Ioo.mem_nhds ⟨vp,vl⟩
  let d := N/2
  let e := N%2
  have n : 2*d+e = N := by unfold d e; omega
  have en : e ≤ 1 := by unfold e; omega
  have M : P =ᶠ[𝓝 v] Z := by
    filter_upwards [J] with b hb
    have bp : 0 < b := hb.1
    have hS : b ∈ S := ⟨bp,hb.2.le.trans (min_le_left _ _)⟩
    have bε : b < ε := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have br : b < Real.sqrt c := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have bx : b^2 < c := (pow_lt_pow_left₀ br bp.le (by decide : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt cp.le)
    have hQ : kernelRate A B (2*b) < 1 := E b bp bε
    have hR : kernelRate B A (2*b) < 1 := by
      rw [show kernelRate B A (2*b) = kernelRate A B (2*b) by unfold kernelRate; ring]
      exact hQ
    obtain ⟨rs,rf⟩ := rate b hS
    have iS := realExteriorDensity_integrable Ap Bp bp hN rs
    have iF := realExteriorDensity_integrable Bp Ap bp hN rf
    have q := pencil_eq_real_exterior_moments ha bp bx d en (by omega) hQ
    dsimp only at q
    change (pencil (2*d+e) c).eval (X b)/((Y b)^2*(X b-1)^(2*(2*d+e)+1)) =
      (b^(2*d+e)/2)*(realMoment A B d e b+(-1:ℂ)^e*realMoment B A d e b).re at q
    rw [realMoment_eq_exterior_projection Ap Bp bp hQ d e (n.symm ▸ iS),
      realMoment_eq_exterior_projection Bp Ap bp hR d e (n.symm ▸ iF),n,reflectionConstant_swap A B b] at q
    have s : (-1:ℝ)^e = (-1:ℝ)^N := by
      rw [← n,pow_add,pow_mul]
      simp only [neg_sq,one_pow,one_mul]
    unfold Z P
    rw [complexExteriorMoment_ofReal A B N bp,complexExteriorMoment_ofReal B A N bp,q]
    simp only [← ofReal_one,← ofReal_neg,← ofReal_pow,← ofReal_mul,← ofReal_add,ofReal_re]
    rw [s]
    ring
  have G := aP.eqOn_of_preconnected_of_eventuallyEq aZ (convex_Ioc _ _).isPreconnected
    (show v ∈ S from ⟨vp,vl.le.trans (min_le_left _ _)⟩) M (show b₀ ∈ S from ⟨b₀p,le_rfl⟩)
  unfold Z at G
  rw [complexExteriorMoment_ofReal A B N b₀p,complexExteriorMoment_ofReal B A N b₀p] at G
  exact G

end GLZ.ExteriorGamma
