module

public import GLZ.SaddleParameter
public import GLZ.SaddleHyperbolicBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds

/-! The normalized quadratic factor is entire, including at the saddle.
An integral Taylor formula yields its derivative and explicit disk bounds. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter
open scoped Topology

noncomputable def saddleCotangent (β : ℝ) : ℝ := Real.cos β/Real.sin β

noncomputable def saddleQuadraticKernel (β : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  (2*(1-(s:ℂ)))*(Complex.cosh (((β*s:ℝ):ℂ)*w)-
    I*(saddleCotangent β:ℂ)*Complex.sinh (((β*s:ℝ):ℂ)*w))

noncomputable def saddleQuadratic (β : ℝ) (w : ℂ) : ℂ :=
  ∫ s in (0:ℝ)..1, saddleQuadraticKernel β w s

noncomputable def saddleQuadraticSlopeKernel (β : ℝ) (w : ℂ) (s : ℝ) : ℂ :=
  (2*(1-(s:ℂ)))*((β*s:ℝ):ℂ)*(Complex.sinh (((β*s:ℝ):ℂ)*w)-
    I*(saddleCotangent β:ℂ)*Complex.cosh (((β*s:ℝ):ℂ)*w))

noncomputable def saddleQuadraticSlope (β : ℝ) (w : ℂ) : ℂ :=
  ∫ s in (0:ℝ)..1, saddleQuadraticSlopeKernel β w s

private theorem saddleQuadraticKernel_deriv (β s : ℝ) (w : ℂ) :
    HasDerivAt (fun x => saddleQuadraticKernel β x s) (saddleQuadraticSlopeKernel β w s) w := by
  let q := ((β*s:ℝ):ℂ)
  have L := (hasDerivAt_id w).const_mul q
  have D := (L.ccosh.sub (L.csinh.const_mul (I*(saddleCotangent β:ℂ)))).const_mul
    (2*(1-(s:ℂ)))
  change HasDerivAt (fun x => saddleQuadraticKernel β x s) _ w at D
  convert D using 1
  unfold saddleQuadraticSlopeKernel q
  simp only [id_eq,mul_one]
  ring

theorem saddleQuadratic_deriv (β : ℝ) (w : ℂ) :
    HasDerivAt (saddleQuadratic β) (saddleQuadraticSlope β w) w := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let K := saddleQuadraticKernel β
  let D := saddleQuadraticSlopeKernel β
  let S := Metric.ball w 1
  let C := Metric.closedBall w 1 ×ˢ Icc (0:ℝ) 1
  have H : Continuous (fun p : ℂ×ℝ => D p.1 p.2) := by unfold D saddleQuadraticSlopeKernel; fun_prop
  have H₀ (u : ℂ) : Continuous (K u) := by unfold K saddleQuadraticKernel; fun_prop
  have H₁ (u : ℂ) : Continuous (D u) := by unfold D saddleQuadraticSlopeKernel; fun_prop
  have HC : IsCompact C := (isCompact_closedBall w 1).prod isCompact_Icc
  obtain ⟨M,hM⟩ := (bddAbove_def.mp (HC.bddAbove_image H.norm.continuousOn))
  have bM : ∀ᵐ s ∂μ, ∀ z ∈ S, ‖D z s‖ ≤ M := by
    filter_upwards [ae_restrict_mem (s := Icc (0:ℝ) 1) (μ := volume) measurableSet_Icc]
      with s hs z hz
    exact hM _ ⟨(z,s),⟨Metric.ball_subset_closedBall hz,hs⟩,rfl⟩
  have i (u : ℂ) : Integrable (K u) μ := (H₀ u).continuousOn.integrableOn_Icc
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w zero_lt_one : S ∈ 𝓝 w)
    (Eventually.of_forall fun u => (i u).aestronglyMeasurable) (i w)
    (H₁ w).aestronglyMeasurable bM continuous_const.continuousOn.integrableOn_Icc
    (Eventually.of_forall fun s u _ => saddleQuadraticKernel_deriv β s u)).2
  have e (G : ℝ → ℂ) : (∫ s, G s ∂μ) = ∫ s in (0:ℝ)..1, G s := by
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
    <;> rfl
  have eK : (fun u => ∫ s, K u s ∂μ) = saddleQuadratic β := funext fun u => e (K u)
  rw [eK,e] at h
  exact h

private theorem norm_unit_integral_le {F : ℝ → ℂ} {G : ℝ → ℝ}
    (cF : Continuous F) (cG : Continuous G)
    (H : ∀ x ∈ Icc (0:ℝ) 1, ‖F x‖ ≤ G x) :
    ‖∫ x in (0:ℝ)..1, F x‖ ≤ ∫ x in (0:ℝ)..1, G x :=
  (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      (cF.norm.intervalIntegrable _ _) (cG.intervalIntegrable _ _) H)

private theorem weighted_power_integral (n : ℕ) :
    (∫ s in (0:ℝ)..1, 2*(1-s)*s^n) = 2/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have b : (fun s : ℝ => 2*(1-s)*s^n) = fun s => 2*(s^n-s^(n+1)) := by
    funext s
    rw [pow_succ]
    ring
  have i (m : ℕ) : IntervalIntegrable (fun s : ℝ => s^m) volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ => s^m)).intervalIntegrable 0 1
  rw [b,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (i n) (i (n+1))]
  simp only [integral_pow,one_pow,Nat.cast_add,Nat.cast_one]
  rw [zero_pow (by omega : n+1 ≠ 0),zero_pow (by omega : n+1+1 ≠ 0)]
  push_cast
  field_simp <;> ring

private theorem weighted_power_integral_complex_zero :
    (∫ s in (0:ℝ)..1, 2*(1-(s:ℂ))) = (1:ℂ) := by
  have e := congrArg Complex.ofReal (weighted_power_integral 0)
  change _ = _ at e
  rw [← intervalIntegral.integral_ofReal] at e
  norm_num at e
  rw [intervalIntegral.integral_const_mul]
  exact e

theorem saddleQuadratic_zero (β : ℝ) : saddleQuadratic β 0 = 1 := by
  unfold saddleQuadratic saddleQuadraticKernel
  simp only [mul_zero,Complex.cosh_zero,Complex.sinh_zero,sub_zero,mul_one]
  exact weighted_power_integral_complex_zero

private theorem weighted_cosh (z : ℂ) :
    z^2*(∫ s in (0:ℝ)..1, (1-(s:ℂ))*Complex.cosh ((s:ℂ)*z)) = Complex.cosh z-1 := by
  let f (u : ℂ) := (1-u)*z*Complex.sinh (u*z)+Complex.cosh (u*z)
  have d (u : ℂ) : HasDerivAt f (z^2*((1-u)*Complex.cosh (u*z))) u := by
    have a := (hasDerivAt_id u).mul_const z
    have b := ((hasDerivAt_id u).const_sub 1).mul_const z
    have e := (b.mul a.csinh).add a.ccosh
    change HasDerivAt f _ u at e
    convert e using 1
    simp only [one_mul,id_eq]
    ring
  have c : Continuous (fun s : ℝ => z^2*((1-(s:ℂ))*Complex.cosh ((s:ℂ)*z))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (d (s:ℂ)).comp_ofReal)
      (c.intervalIntegrable 0 1)]
  simp [f]

private theorem weighted_sinh (z : ℂ) :
    z^2*(∫ s in (0:ℝ)..1, (1-(s:ℂ))*Complex.sinh ((s:ℂ)*z)) = Complex.sinh z-z := by
  let f (u : ℂ) := (1-u)*z*Complex.cosh (u*z)+Complex.sinh (u*z)
  have d (u : ℂ) : HasDerivAt f (z^2*((1-u)*Complex.sinh (u*z))) u := by
    have a := (hasDerivAt_id u).mul_const z
    have b := ((hasDerivAt_id u).const_sub 1).mul_const z
    have e := (b.mul a.ccosh).add a.csinh
    change HasDerivAt f _ u at e
    convert e using 1
    simp only [one_mul,id_eq]
    ring
  have c : Continuous (fun s : ℝ => z^2*((1-(s:ℂ))*Complex.sinh ((s:ℂ)*z))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (d (s:ℂ)).comp_ofReal)
      (c.intervalIntegrable 0 1)]
  simp [f]

theorem saddleParameter_quadratic {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (w : ℂ) :
    saddleParameter W (Real.cos β) ((β:ℂ)*I+(β:ℂ)*w)-saddleValue W β =
      ((β^2*Real.sin β:ℝ):ℂ)*w^2*saddleQuadratic β w := by
  let z := (β:ℂ)*w
  let k := (saddleCotangent β:ℂ)
  let F (s : ℝ) := (1-(s:ℂ))*Complex.cosh ((s:ℂ)*z)
  let G (s : ℝ) := (1-(s:ℂ))*Complex.sinh ((s:ℂ)*z)
  have f : Continuous F := by unfold F; fun_prop
  have g : Continuous G := by unfold G; fun_prop
  have e : saddleQuadratic β w = 2*((∫ s in (0:ℝ)..1, F s)-
      (I*k)*(∫ s in (0:ℝ)..1, G s)) := by
    have e₀ (s : ℝ) : saddleQuadraticKernel β w s = 2*(F s-(I*k)*G s) := by
      unfold saddleQuadraticKernel F G z k
      push_cast
      ring
    unfold saddleQuadratic
    simp_rw [e₀]
    have i : IntervalIntegrable (fun s => (I*k)*G s) volume 0 1 :=
      (g.const_mul (I*k)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f.intervalIntegrable _ _) i,
      intervalIntegral.integral_const_mul]
  have sp : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have ks : (Real.sin β:ℂ)*k = (Real.cos β:ℂ) := by
    unfold k saddleCotangent
    rw [ofReal_div]
    calc
      _ = (Real.cos β:ℂ)*((Real.sin β:ℂ)/(Real.sin β:ℂ)) := by ring
      _ = _ := by rw [div_self (ofReal_ne_zero.mpr sp.ne'),mul_one]
  rw [saddleParameter_sub_saddle,e]
  have H := weighted_cosh z
  have G' := weighted_sinh z
  change z^2*(∫ s in (0:ℝ)..1, F s) = _ at H
  change z^2*(∫ s in (0:ℝ)..1, G s) = _ at G'
  have he : ((β^2*Real.sin β:ℝ):ℂ)*w^2 = (Real.sin β:ℂ)*z^2 := by
    unfold z
    push_cast
    ring
  rw [he]
  calc
    _ = 2*(Real.sin β:ℂ)*(Complex.cosh z-1)-
        2*I*((Real.sin β:ℂ)*k)*(Complex.sinh z-z) := by rw [ks]
    _ = _ := by rw [← H,← G']; ring

private theorem cosh_sinh_bounds {β s : ℝ} (βp : 0 ≤ β) (βU : β ≤ 8/5)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hs : s ∈ Icc (0:ℝ) 1) :
    let z := ((β*s:ℝ):ℂ)*w
    ‖Complex.cosh z-1‖ ≤ (5/8)*(β*s)^2 ∧
      ‖Complex.cosh z‖ ≤ 1+(5/8)*(β*s)^2 ∧
      ‖Complex.sinh z‖ ≤ β*s+(1/5)*(β*s)^3 := by
  let z := ((β*s:ℝ):ℂ)*w
  have bs : 0 ≤ β*s := mul_nonneg βp hs.1
  have U : ‖z‖ ≤ β*s := by
    unfold z
    rw [norm_mul,norm_real,Real.norm_of_nonneg bs]
    exact mul_le_of_le_one_right bs hw
  have V : ‖z‖ ≤ 8/5 := U.trans ((mul_le_of_le_one_right βp hs.2).trans βU)
  have A := (norm_cosh_sub_one_saddle V).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) U 2) (by norm_num))
  have C := norm_add_le (Complex.cosh z-1) 1
  rw [sub_add_cancel,norm_one] at C
  have H := norm_add_le (Complex.sinh z-z) z
  rw [sub_add_cancel] at H
  have B := (norm_sinh_sub_id_saddle V).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) U 3) (by norm_num))
  exact ⟨A,by linarith only [C,A],by linarith only [H,U,B]⟩

theorem saddleQuadratic_disk_bounds {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖saddleQuadratic β w-1‖ ≤ 2/5 ∧ ‖saddleQuadraticSlope β w‖ ≤ 13/20 := by
  let c := saddleCot β
  let k := saddleCotangent β
  have bp := hβ.1.le
  have βU : β ≤ 8/5 := by linarith only [hβ.2,Real.pi_lt_d2]
  have b₂ : β^2 ≤ (64/25:ℝ) := (pow_le_pow_left₀ bp βU 2).trans_eq (by norm_num)
  obtain ⟨c₀,c₁⟩ := saddleCot_bounds hβ
  have kc : k*β = c := by unfold k c saddleCotangent saddleCot; ring
  have k₀ : 0 ≤ k := nonneg_of_mul_nonneg_right (by rw [mul_comm,kc]; exact c₀) hβ.1
  have K : c ≤ 1 := by linarith only [c₁,sq_nonneg β]
  let F (s : ℝ) := saddleQuadraticKernel β w s-2*(1-(s:ℂ))
  let J (s : ℝ) := 2*(1-s)*((5/8)*β^2*s^2+c*s+(c*β^2/5)*s^3)
  let L (s : ℝ) := 2*(1-s)*(β^2*s^2+(β^4/5)*s^4+c*s+(5/8)*c*β^2*s^3)
  have f (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖F s‖ ≤ J s := by
    let z := ((β*s:ℝ):ℂ)*w
    obtain ⟨a,_,b⟩ := cosh_sinh_bounds bp βU hw hs
    have e : F s = (2*(1-(s:ℂ)))*((Complex.cosh z-1)-I*(k:ℂ)*Complex.sinh z) := by
      unfold F saddleQuadraticKernel z k
      ring
    have i : ‖I*(k:ℂ)*Complex.sinh z‖ ≤ c*s+(c*β^2/5)*s^3 := by
      rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg k₀]
      exact (mul_le_mul_of_nonneg_left b k₀).trans_eq (by rw [← kc]; ring)
    rw [e,norm_mul,← ofReal_one,← ofReal_sub,← ofReal_ofNat,← ofReal_mul,norm_real,
      Real.norm_of_nonneg (by linarith only [hs.2] : 0 ≤ 2*(1-s))]
    have P := (norm_sub_le (Complex.cosh z-1) (I*(k:ℂ)*Complex.sinh z)).trans (add_le_add a i)
    exact (mul_le_mul_of_nonneg_left P (by linarith only [hs.2])).trans_eq (by unfold J; ring)
  have l (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖saddleQuadraticSlopeKernel β w s‖ ≤ L s := by
    let z := ((β*s:ℝ):ℂ)*w
    obtain ⟨_,a,b⟩ := cosh_sinh_bounds bp βU hw hs
    have e : saddleQuadraticSlopeKernel β w s =
        ((2*(1-s):ℝ):ℂ)*((β*s:ℝ):ℂ)*(Complex.sinh z-I*(k:ℂ)*Complex.cosh z) := by
      unfold saddleQuadraticSlopeKernel z k
      push_cast
      rfl
    have P : ‖I*(k:ℂ)*Complex.cosh z‖ ≤ k*(1+(5/8)*(β*s)^2) := by
      rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg k₀]
      exact mul_le_mul_of_nonneg_left a k₀
    have T := (norm_sub_le (Complex.sinh z) (I*(k:ℂ)*Complex.cosh z)).trans (add_le_add b P)
    rw [e,norm_mul,norm_mul,norm_real,norm_real,
      Real.norm_of_nonneg (by linarith only [hs.2] : 0 ≤ 2*(1-s)),
      Real.norm_of_nonneg (mul_nonneg bp hs.1)]
    exact (mul_le_mul_of_nonneg_left T (mul_nonneg (by linarith only [hs.2]) (mul_nonneg bp hs.1))).trans_eq
      (by unfold L; rw [← kc]; ring)
  have FK : Continuous (saddleQuadraticKernel β w) := by unfold saddleQuadraticKernel; fun_prop
  have FE : saddleQuadratic β w-1 = ∫ s in (0:ℝ)..1, F s := by
    unfold saddleQuadratic F
    rw [intervalIntegral.integral_sub (FK.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => 2*(1-(s:ℂ))).intervalIntegrable 0 1),
      weighted_power_integral_complex_zero]
  have fbd := norm_unit_integral_le (by unfold F; fun_prop : Continuous F)
    (by unfold J; fun_prop : Continuous J) f
  have lbd := norm_unit_integral_le (by unfold saddleQuadraticSlopeKernel; fun_prop)
    (by unfold L; fun_prop : Continuous L) l
  have HJ : (∫ s in (0:ℝ)..1, J s) = (5/48)*β^2+c/3+c*β^2/50 := by
    have H : J = fun s => (5/8)*β^2*(2*(1-s)*s^2)+c*(2*(1-s)*s^1)+(c*β^2/5)*(2*(1-s)*s^3) := by
      funext s
      unfold J
      ring
    rw [H,intervalIntegral.integral_add,intervalIntegral.integral_add]
    · simp_rw [intervalIntegral.integral_const_mul,weighted_power_integral]
      norm_num
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have HL : (∫ s in (0:ℝ)..1, L s) = β^2/6+β^4/75+c/3+(5/80)*c*β^2 := by
    have H : L = fun s => β^2*(2*(1-s)*s^2)+(β^4/5)*(2*(1-s)*s^4)+
        c*(2*(1-s)*s^1)+((5/8)*c*β^2)*(2*(1-s)*s^3) := by
      funext s
      unfold L
      ring
    rw [H,intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_add]
    · simp_rw [intervalIntegral.integral_const_mul,weighted_power_integral]
      norm_num
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [← FE,HJ] at fbd
  rw [HL] at lbd
  refine ⟨fbd.trans ?_,lbd.trans ?_⟩
  · nlinarith only [c₁,b₂,mul_le_mul_of_nonneg_right K (sq_nonneg β)]
  · nlinarith only [c₁,b₂,mul_le_mul_of_nonneg_right c₁ (sq_nonneg β),sq_nonneg (β^2)]

end GLZ.PositivePhase
