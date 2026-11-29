module

public import GLZ.AiryInitial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A global bound for the Airy kernel on the oscillatory half-axis,
obtained from the real differential equation and the initial enclosures. -/

@[expose] public section

namespace GLZ.AirySeries

open Complex MeasureTheory Set

noncomputable def airyValue (x : ℝ) : ℝ := rayValue x/Real.pi

private theorem rayJet_at_zero (n : ℕ) :
    rayJet n 0 = rayDirection^(n+1)*(cubicMoment n:ℂ) := by
  simp only [rayJet,rayIntegrand,rayExponent,ofReal_zero,zero_mul,add_zero,
    mul_assoc,← ofReal_pow,← ofReal_exp,← ofReal_mul,integral_const_mul,
    cubicMoment]
  have h : (∫ t in Ioi (0:ℝ), ((t^n*Real.exp (-(1/3:ℝ)*t^3):ℝ):ℂ)) =
      Complex.ofReal (∫ t in Ioi (0:ℝ), t^n*Real.exp (-(1/3:ℝ)*t^3)) :=
    integral_ofReal (𝕜 := ℂ)
  rw [h]

private theorem rayDirection_imaginary (n : ℕ) :
    (rayDirection^n).im = Real.sin ((n:ℝ)*(Real.pi/3)) := by
  rw [rayDirection,← Complex.exp_nat_mul,Complex.exp_im]
  simp only [mul_re,mul_im,natCast_re,natCast_im,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,mul_one,add_zero,sub_zero,Real.exp_zero,one_mul]

private theorem ray_initial :
    rayValue 0 = (Real.sqrt 3/2)*cubicMoment 0 ∧
      deriv rayValue 0 = (Real.sqrt 3/2)*cubicMoment 1 := by
  have h0 : rayValue 0 = (rayJet 0 0).im := by
    simp only [rayValue,rayJet,rayIntegrand,rayExponent,zero_add,pow_one,pow_zero,mul_one]
  rw [h0,(rayValue_derivative 0).deriv,rayJet_at_zero,rayJet_at_zero]
  simp only [mul_im,ofReal_im,ofReal_re,mul_zero,zero_add,rayDirection_imaginary]
  have θ : Real.sin (2*(Real.pi/3)) = Real.sqrt 3/2 := by
    rw [show 2*(Real.pi/3) = Real.pi-Real.pi/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  constructor
  · norm_num [Real.sin_pi_div_three]
  · simp only [show ((1+1:ℕ):ℝ) = 2 by norm_num,θ]

theorem airyValue_deriv (x : ℝ) :
    HasDerivAt airyValue ((rayJet 1 x).im/Real.pi) x :=
  (rayValue_derivative x).div_const _

theorem airyValue_ode (x : ℝ) :
    HasDerivAt (deriv airyValue) (-(x*airyValue x)) x := by
  have E : deriv airyValue = fun t => deriv rayValue t/Real.pi := by
    funext t
    rw [(airyValue_deriv t).deriv,(rayValue_derivative t).deriv]
  rw [E]
  convert (rayValue_second_derivative x).div_const Real.pi using 1
  unfold airyValue
  ring

private theorem airyValue_initial_bounds :
    0 ≤ airyValue 0 ∧ airyValue 0 < 356/1000 ∧
      0 ≤ deriv airyValue 0 ∧ deriv airyValue 0 < 260/1000 := by
  have hs : Real.sqrt 3/2 < (867/1000:ℝ) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have p : Real.sqrt 3 < (1734/1000:ℝ) :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [h]; norm_num)
    linarith
  have b (j : ℕ) {M R : ℝ} (hm : cubicMoment j < M) (hR : 0 < R)
      (h : (867/1000:ℝ)*M < (3.14:ℝ)*R) :
      (Real.sqrt 3/2)*cubicMoment j/Real.pi < R := by
    have pp : 0 < cubicMoment j := cubicMoment_pos _
    apply (div_lt_iff₀ Real.pi_pos).mpr
    calc
      _ < (867/1000:ℝ)*M := mul_lt_mul' hs.le hm pp.le (by norm_num)
      _ < _ := h
      _ ≤ R*Real.pi := by
        rw [mul_comm R]
        exact mul_le_mul_of_nonneg_right Real.pi_gt_d2.le hR.le
  have a : airyValue 0 = (Real.sqrt 3/2)*cubicMoment 0/Real.pi := by rw [airyValue,ray_initial.1]
  have c : deriv airyValue 0 = (Real.sqrt 3/2)*cubicMoment 1/Real.pi := by
    rw [(airyValue_deriv 0).deriv,← (rayValue_derivative 0).deriv,ray_initial.2]
  rw [a,c]
  have p (j : ℕ) : 0 ≤ (Real.sqrt 3/2)*cubicMoment j/Real.pi :=
    div_nonneg (mul_nonneg (by positivity) (cubicMoment_pos j).le) Real.pi_pos.le
  exact ⟨p 0,b 0 cubicMoment_zero_bounds.2 (by norm_num) (by norm_num),
    p 1,b 1 cubicMoment_one_bounds.2 (by norm_num) (by norm_num)⟩

private noncomputable def energy (x : ℝ) : ℝ :=
  (airyValue x)^2+(deriv airyValue x)^2

private theorem energy_deriv (x : ℝ) :
    HasDerivAt energy (2*(1-x)*airyValue x*deriv airyValue x) x := by
  have D := (airyValue_deriv x)
  rw [← D.deriv] at D
  have h := (D.pow 2).add ((airyValue_ode x).pow 2)
  change HasDerivAt energy _ x at h
  convert h using 1
  ring

private theorem energy_small {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    energy x ≤ Real.exp (1/2)*energy 0 := by
  let p (x : ℝ) := -(x-x^2/2)
  let E (x : ℝ) := Real.exp (p x)*energy x
  have pd (x : ℝ) : HasDerivAt p (-(1-x)) x := by
    have h := (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2))).neg
    change HasDerivAt p _ x at h
    convert h using 1
    norm_num [id]
  have D (x : ℝ) :
      HasDerivAt E (-(1-x)*Real.exp (p x)*(airyValue x-deriv airyValue x)^2) x := by
    have h := ((pd x).exp.mul (energy_deriv x))
    change HasDerivAt E _ x at h
    convert h using 1
    unfold energy
    ring
  have A : AntitoneOn E (Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun x _ => (D x).continuousAt.continuousWithinAt)
      (fun x _ => (D x).hasDerivWithinAt)
    intro x hx
    have h := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [h.2]) (Real.exp_pos _).le) (sq_nonneg _)
  have h : E x ≤ E 0 := A (left_mem_Icc.mpr (by norm_num)) hx hx.1
  have p0 : E 0 = energy 0 := by simp [E,p]
  rw [p0] at h
  have P : Real.exp (-p x) ≤ Real.exp (1/2) := by
    apply Real.exp_le_exp.mpr
    dsimp only [p]
    nlinarith [sq_nonneg (x-1)]
  have EP : 0 ≤ energy 0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have Q := mul_le_mul_of_nonneg_left h (Real.exp_pos (-p x)).le
  change Real.exp (-p x)*(Real.exp (p x)*energy x) ≤ _ at Q
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at Q
  exact Q.trans (mul_le_mul_of_nonneg_right P EP)

private theorem energy_large {x : ℝ} (hx : 1 ≤ x) :
    (airyValue x)^2+(deriv airyValue x)^2/x ≤ energy 1 := by
  let E (x : ℝ) := (airyValue x)^2+(deriv airyValue x)^2/x
  have D (x : ℝ) (hx : 0 < x) : HasDerivAt E (-(deriv airyValue x)^2/x^2) x := by
    have d := airyValue_deriv x
    rw [← d.deriv] at d
    have h := (d.pow 2).add (((airyValue_ode x).pow 2).div (hasDerivAt_id x) hx.ne')
    change HasDerivAt E _ x at h
    convert h using 1
    simp only [id_eq,Pi.pow_apply]
    field_simp
    ring
  have A : AntitoneOn E (Ici 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    · exact fun t (ht : 1 ≤ t) => (D t (by linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : 1 ≤ t := interior_subset ht
      exact (D t (by linarith)).hasDerivWithinAt
    · intro t ht
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  calc
    _ ≤ E 1 := A (by exact le_rfl) hx hx
    _ = _ := by simp [E,energy]

private theorem energy_at_zero_bound : Real.exp (1/2)*energy 0 < (3/5:ℝ)^2 := by
  have e := airyValue_initial_bounds
  have E0 : energy 0 < (195/1000:ℝ) := by
    unfold energy
    nlinarith [pow_lt_pow_left₀ e.2.1 e.1 (by decide : (2:ℕ) ≠ 0),
      pow_lt_pow_left₀ e.2.2.2 e.2.2.1 (by decide : (2:ℕ) ≠ 0)]
  have exp_half : Real.exp (1/2) < (7/4:ℝ) := by
    have t : (Real.exp (1/2))^2 = Real.exp 1 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    apply (sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [t]
    exact Real.exp_one_lt_three.trans (by norm_num)
  exact (mul_lt_mul' exp_half.le E0 (by unfold energy; positivity) (by norm_num)).trans (by norm_num)

theorem airyValue_abs_lt {x : ℝ} (hx : 0 ≤ x) : |airyValue x| < 3/5 := by
  have P : (airyValue x)^2 ≤ Real.exp (1/2)*energy 0 := by
    rcases le_total x 1 with h | h
    · exact (le_add_of_nonneg_right (sq_nonneg (deriv airyValue x))).trans (energy_small ⟨hx,h⟩)
    · exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith))).trans
        ((energy_large h).trans (energy_small ⟨by norm_num,le_rfl⟩))
  apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  exact P.trans_lt energy_at_zero_bound

theorem airyValue_deriv_abs_lt {x : ℝ} (hx : 1 ≤ x) :
    |deriv airyValue x| < (3/5)*Real.sqrt x := by
  have xp : 0 < x := zero_lt_one.trans_le hx
  have E : (deriv airyValue x)^2/x < (3/5:ℝ)^2 :=
    (le_add_of_nonneg_left (sq_nonneg (airyValue x))).trans_lt
      ((energy_large hx).trans_lt ((energy_small ⟨by norm_num,le_rfl⟩).trans_lt energy_at_zero_bound))
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt xp.le]
  exact (div_lt_iff₀ xp).mp E

theorem airyValue_signed_probe_lower (i : Fin 4) :
    (337/1000:ℝ) < (-1:ℝ)^(i.val+1)*airyValue (coordinate i) := by
  have h₀ : initial 0 = (Real.sqrt 3/2)*cubicMoment 0 := by
    simp only [initial,rayDirection_imaginary]
    norm_num [Real.sin_pi_div_three]
  have h₁ : initial 1 = (Real.sqrt 3/2)*cubicMoment 1 := by
    simp only [initial,rayDirection_imaginary]
    rw [show (((1+1:ℕ):ℝ)*(Real.pi/3)) = Real.pi-Real.pi/3 by push_cast; ring,
      Real.sin_pi_sub,Real.sin_pi_div_three]
    norm_num
  have sr : (866/1000:ℝ) < Real.sqrt 3/2 := by
    have s : (1732/1000:ℝ) < Real.sqrt 3 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have p : (354/1000:ℝ)*Real.pi < initial 0 := by
    rw [h₀]
    have Q := mul_lt_mul' sr.le cubicMoment_zero_bounds.1 (by norm_num)
      (by positivity : 0 < Real.sqrt 3/2)
    have P := mul_lt_mul_of_pos_left Real.pi_lt_d2 (by norm_num : (0:ℝ) < 354/1000)
    linarith only [P,Q]
  have q : (258/1000:ℝ)*Real.pi < initial 1 := by
    rw [h₁]
    have Q := mul_lt_mul' sr.le cubicMoment_one_bounds.1 (by norm_num)
      (by positivity : 0 < Real.sqrt 3/2)
    have P := mul_lt_mul_of_pos_left Real.pi_lt_d2 (by norm_num : (0:ℝ) < 258/1000)
    linarith only [P,Q]
  have pp : 0 < initial 0 := (by positivity : 0 < (354/1000:ℝ)*Real.pi).trans p
  have qp : 0 < initial 1 := (by positivity : 0 < (258/1000:ℝ)*Real.pi).trans q
  have T := projection_lower pp.le qp.le (add_pos pp qp) i
  rw [airyValue,← mul_div_assoc]
  apply (lt_div_iff₀ Real.pi_pos).mpr
  rw [rayValue_series]
  refine lt_trans ?_ T
  linarith only [mul_lt_mul_of_pos_left p (by norm_num : (0:ℝ) < 12/25),
    mul_lt_mul_of_pos_left q (by norm_num : (0:ℝ) < 13/20),Real.pi_pos]

end GLZ.AirySeries
