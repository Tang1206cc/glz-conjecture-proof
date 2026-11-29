module

public import GLZ.AiryIntegratedComparison
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Gamma

/-! The slant error has a polynomial Gaussian majorant. Keeping the
quadratic bound on the hyperbolic cosine yields fractional Gamma moments
over the whole radial range. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Finset MeasureTheory

theorem cosh_le_quadratic_of_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 9/4) :
    Real.cosh x ≤ 1+(4/5)*x^2 := by
  let F (n : ℕ) := x^(2*n)/((2*n).factorial:ℝ)
  have q : x^2 ≤ (81/16:ℝ) := (pow_le_pow_left₀ hx h 2).trans_eq (by norm_num)
  have step (n : ℕ) : F (n+2+1) ≤ F (n+2)*(1/5) := by
    let A := ((2*(n+2)+1:ℕ):ℝ)
    let B := ((2*(n+2)+2:ℕ):ℝ)
    have ap : 5 ≤ A := by unfold A; exact_mod_cast (show 5 ≤ 2*(n+2)+1 by omega)
    have bp : 6 ≤ B := by unfold B; exact_mod_cast (show 6 ≤ 2*(n+2)+2 by omega)
    have p : 0 < A*B := by positivity
    have f : 0 < ((2*(n+2)).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have U : x^2/(A*B) ≤ 1/5 := by
      apply (div_le_iff₀ p).mpr
      nlinarith only [q,mul_le_mul ap bp (by norm_num : (0:ℝ) ≤ 6) (by linarith : 0 ≤ A)]
    have e : F (n+2+1) = F (n+2)*(x^2/(A*B)) := by
      unfold F
      rw [show 2*(n+2+1) = 2*(n+2)+2 by omega,pow_add,
        show (2*(n+2)+2).factorial =
          (2*(n+2)+2)*(2*(n+2)+1)*(2*(n+2)).factorial by
            rw [show 2*(n+2)+2 = (2*(n+2)+1)+1 by omega,Nat.factorial_succ,
              Nat.factorial_succ]
            exact (Nat.mul_assoc _ _ _).symm]
      simp only [Nat.cast_mul]
      change x^(2*(n+2))*x^2/(B*A*((2*(n+2)).factorial:ℝ)) = _
      field_simp [show A ≠ 0 by linarith,show B ≠ 0 by linarith,f.ne'] <;> ring
    rw [e]
    exact mul_le_mul_of_nonneg_left U (by unfold F; positivity)
  have tail (n : ℕ) : F (n+2) ≤ F 2*(1/5:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+2 = n+2+1 by omega,pow_succ,← mul_assoc]
      exact (step n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hF : Summable F := (Real.hasSum_cosh x).summable
  have hT : Summable (fun n => F (n+2)) := (summable_nat_add_iff 2).mpr hF
  have hG := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (1/5:ℝ) < 1)).mul_left (F 2)
  have e : Real.cosh x = (F 0+F 1)+∑' n, F (n+2) := by
    rw [← (Real.hasSum_cosh x).tsum_eq]
    change (∑' n, F n) = _
    rw [← hF.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ]
  have B := (hT.tsum_le_tsum tail hG.summable).trans_eq hG.tsum_eq
  rw [e]
  have H : (F 0+F 1)+F 2*(1-(1/5:ℝ))⁻¹ ≤ 1+(4/5)*x^2 := by
    norm_num [F,Nat.factorial]
    nlinarith only [mul_le_mul_of_nonneg_right q (sq_nonneg x),sq_nonneg x]
  exact (add_le_add_right B _).trans H

private theorem norm_slant_le {β v : ℝ} (hβ : 0 ≤ β) (hv : 0 ≤ v) :
    ‖(v:ℂ)+((β+v:ℝ):ℂ)*I‖ ≤ β+Real.sqrt 2*v := by
  have e : (v:ℂ)+((β+v:ℝ):ℂ)*I = (β:ℂ)*I+(v:ℂ)*(1+I) := by push_cast; ring
  have n : ‖(1+I:ℂ)‖ = Real.sqrt 2 := by rw [Complex.norm_def,Complex.normSq_apply]; norm_num [add_re,add_im]
  rw [e]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_mul,norm_mul,norm_I,mul_one,n,norm_real,norm_real,
      Real.norm_of_nonneg hβ,Real.norm_of_nonneg hv]
    ring)

private theorem norm_slant_le_nine_fourths {β v : ℝ} (hβ : 0 ≤ β) (hv : 0 ≤ v)
    (hδ : β+v ≤ Real.pi/2) :
    ‖(v:ℂ)+((β+v:ℝ):ℂ)*I‖ ≤ 9/4 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,zero_add,add_zero,mul_one,sub_zero]
  apply (Real.sqrt_le_left (by norm_num)).mpr
  have L : v ≤ 63/40 := by linarith only [hβ,hδ,Real.pi_lt_d2]
  have R : β+v ≤ 63/40 := by linarith only [hδ,Real.pi_lt_d2]
  have l := pow_le_pow_left₀ hv L 2
  have r := pow_le_pow_left₀ (add_nonneg hβ hv) R 2
  nlinarith only [l,r]

private theorem slant_gaussian_decay {β : ℝ} (h₀ : 0 ≤ β) (h : β ≤ 17/50) :
    (6/5:ℝ)*β ≤ (4/Real.pi)*Real.sin β := by
  rcases eq_or_lt_of_le h₀ with rfl | hp
  · simp
  · have S := Real.sin_gt_sub_cube hp
    have bsq := pow_le_pow_left₀ h₀ h 2
    have K : (49/50:ℝ)*β ≤ Real.sin β := by
      nlinarith only [S,mul_le_mul_of_nonneg_right bsq h₀,h₀]
    have Q : (5/4:ℝ) ≤ 4/Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d2])
    exact (show (6/5:ℝ)*β ≤ (5/4)*((49/50)*β) by nlinarith only [h₀]).trans
      (mul_le_mul Q K (by positivity) (by positivity))

theorem slantKernelError_le_gaussian {ν β t v : ℝ} (hν : 0 ≤ ν)
    (hβ : β ∈ Icc (0:ℝ) (17/50)) (ht : 0 ≤ t) (hv : v ∈ Icc (0:ℝ) (Real.pi/2-β)) :
    slantKernelError ν β t v ≤
      (t/60)*(((β+Real.sqrt 2*v)^5+(4/5)*(β+Real.sqrt 2*v)^7)*
        Real.exp (-(6/5)*β*t*v^2)) := by
  let z := (v:ℂ)+((β+v:ℝ):ℂ)*I
  let s := β+Real.sqrt 2*v
  have bd := norm_slant_le hβ.1 hv.1
  have n := norm_slant_le_nine_fourths hβ.1 hv.1 (by linarith only [hv.2])
  have c := cosh_le_quadratic_of_small (norm_nonneg z) n
  have u : ‖z‖^5*Real.cosh ‖z‖ ≤ s^5+(4/5)*s^7 := by
    calc
      _ ≤ ‖z‖^5*(1+(4/5)*‖z‖^2) :=
        mul_le_mul_of_nonneg_left c (pow_nonneg (norm_nonneg z) _)
      _ = ‖z‖^5+(4/5)*‖z‖^7 := by ring
      _ ≤ _ := add_le_add (pow_le_pow_left₀ (norm_nonneg _) bd 5)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bd 7) (by norm_num))
  have e : Real.exp (-t*(ν*v^3/3+(4/Real.pi)*Real.sin β*v^2)) ≤
      Real.exp (-(6/5)*β*t*v^2) := by
    apply Real.exp_le_exp.mpr
    have X := mul_le_mul_of_nonneg_right (slant_gaussian_decay hβ.1 hβ.2) (sq_nonneg v)
    have N : 0 ≤ ν*v^3/3 := by have hh := hv.1; positivity
    nlinarith only [mul_le_mul_of_nonneg_left X ht,mul_nonneg ht N]
  unfold slantKernelError
  change _*(t*‖z‖^5*Real.cosh ‖z‖/60) ≤ _
  rw [show t*‖z‖^5*Real.cosh ‖z‖/60 = (t/60)*(‖z‖^5*Real.cosh ‖z‖) by ring]
  refine (mul_le_mul e (mul_le_mul_of_nonneg_left u (by positivity))
    (by positivity) (Real.exp_pos _).le).trans_eq (by unfold s; ring)

noncomputable def gaussianPolynomialMoment (d : ℕ) (β q : ℝ) : ℝ :=
  ∑ k ∈ range (d+1), (d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k*
    (q^(-(((k:ℝ)+1)/2))*(Real.Gamma (((k:ℝ)+1)/2)/2))

theorem gaussianPolynomial_integral {β q : ℝ} (hq : 0 < q) (d : ℕ) :
    let f := fun v : ℝ => (β+Real.sqrt 2*v)^d*Real.exp (-q*v^2)
    IntegrableOn f (Ioi 0) ∧ (∫ v in Ioi (0:ℝ), f v) = gaussianPolynomialMoment d β q := by
  let f (v : ℝ) := (β+Real.sqrt 2*v)^d*Real.exp (-q*v^2)
  let c (k : ℕ) : ℝ := (d.choose k:ℝ)*β^(d-k)*(Real.sqrt 2)^k
  let g (k : ℕ) (v : ℝ) : ℝ := v^k*Real.exp (-q*v^2)
  have pk (k : ℕ) : (-1:ℝ) < (k:ℝ) := (by norm_num : (-1:ℝ) < 0).trans_le (Nat.cast_nonneg _)
  have hi (k : ℕ) : IntegrableOn (g k) (Ioi (0:ℝ)) := by
    simpa only [g,Real.rpow_natCast,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (k:ℝ)) (b := q)
        (pk k) (by norm_num) hq
  have eq (v : ℝ) : f v = ∑ k ∈ range (d+1), c k*g k v := by
    unfold f
    rw [add_comm β,add_pow,sum_mul]
    apply sum_congr rfl
    intro k _
    unfold c g
    rw [mul_pow]
    ring
  have eq' := funext eq
  have H : IntegrableOn f (Ioi 0) := by
    rw [eq']
    exact integrable_finsetSum _ fun k _ => (hi k).const_mul (c k)
  change IntegrableOn f (Ioi 0) ∧ (∫ v in Ioi (0:ℝ), f v) = _
  refine ⟨H,?_⟩
  rw [eq',integral_finsetSum _ (fun k _ => (hi k).const_mul (c k))]
  unfold gaussianPolynomialMoment
  apply sum_congr rfl
  intro k _
  rw [integral_const_mul]
  have E := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (k:ℝ)) (b := q)
    (by norm_num) (pk k) hq
  simp only [Real.rpow_natCast,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num] at E
  change c k*(∫ v in Ioi (0:ℝ), g k v) = _
  rw [show (∫ v in Ioi (0:ℝ), g k v) = _ from E]
  unfold c
  rw [neg_div]
  ring

end GLZ.PositivePhase
