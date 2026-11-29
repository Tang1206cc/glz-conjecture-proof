module

public import GLZ.ReciprocalGamma

/-! Absolute domination of the entire kernel in the exterior double Gamma
integral. The radius is proportional to the geometric mean of the two
positive integration variables. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex

noncomputable def gammaFactor (X : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(Real.log X:ℂ)*w)*(Gamma (1-w))⁻¹

noncomputable def doubleKernel (A B X Y : ℝ) (z : ℂ) : ℂ :=
  gammaFactor X ((A:ℂ)*z)*gammaFactor Y (-((B:ℂ)*z))

theorem gammaFactor_entire (X : ℝ) : Differentiable ℂ (gammaFactor X) := by
  unfold gammaFactor
  have t : Differentiable ℂ (fun w : ℂ => -(Real.log X:ℂ)*w) := by fun_prop
  have u : Differentiable ℂ (fun w : ℂ => 1-w) := by fun_prop
  exact (differentiable_exp.comp t).mul (differentiable_one_div_Gamma.comp u)

theorem doubleKernel_entire (A B X Y : ℝ) : Differentiable ℂ (doubleKernel A B X Y) := by
  unfold doubleKernel
  have a : Differentiable ℂ (fun z : ℂ => (A:ℂ)*z) := by fun_prop
  have b : Differentiable ℂ (fun z : ℂ => -((B:ℂ)*z)) := by fun_prop
  exact ((gammaFactor_entire X).comp a).mul ((gammaFactor_entire Y).comp b)

private theorem gammaFactor_growth {C X : ℝ} (Cp : 0 < C)
    (hC : ∀ w : ℂ, ‖(Gamma (1-w))⁻¹‖ ≤ C*Real.exp (8*‖w‖)*(1+‖w‖)^w.re)
    (w : ℂ) :
    ‖gammaFactor X w‖ ≤
      C*Real.exp (8*‖w‖+‖w‖ * |Real.log (1+‖w‖)-Real.log X|) := by
  have eq : (-(Real.log X:ℂ)*w).re = -Real.log X*w.re := by
    simp [mul_re]
  rw [gammaFactor,norm_mul,norm_exp,eq]
  have D : w.re*(Real.log (1+‖w‖)-Real.log X) ≤ ‖w‖ * |Real.log (1+‖w‖)-Real.log X| := calc
    _ ≤ |w.re*(Real.log (1+‖w‖)-Real.log X)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_re_le_norm w) (abs_nonneg _)
  calc
    _ ≤ Real.exp (-Real.log X*w.re)*(C*Real.exp (8*‖w‖)*(1+‖w‖)^w.re) :=
      mul_le_mul_of_nonneg_left (hC w) (Real.exp_pos _).le
    _ = C*Real.exp (8*‖w‖+w.re*(Real.log (1+‖w‖)-Real.log X)) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      rw [show (8:ℝ)*‖w‖+w.re*(Real.log (1+‖w‖)-Real.log X) =
        -Real.log X*w.re + 8*‖w‖ + Real.log (1+‖w‖)*w.re by ring]
      rw [Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) Cp.le

private theorem geometric_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*y * |Real.log y-Real.log x| ≤ x^2+y^2 := by
  have one_side {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      x*y * |Real.log y-Real.log x| ≤ x^2+y^2 := by
    have hy : 0 < y := hx.trans_le hxy
    have l : 0 ≤ Real.log y-Real.log x := sub_nonneg.mpr (Real.log_le_log hx hxy)
    rw [abs_of_nonneg l,← Real.log_div hy.ne' hx.ne']
    calc
      _ ≤ x*y*(y/x) := mul_le_mul_of_nonneg_left
        (Real.log_le_self (div_nonneg hy.le hx.le)) (mul_pos hx hy).le
      _ = y^2 := by field_simp
      _ ≤ _ := by linarith [sq_nonneg x]
  rcases le_total x y with h | h
  · exact one_side hx h
  · simpa only [mul_comm y x,abs_sub_comm (Real.log x) (Real.log y),add_comm (y^2) (x^2)] using
      one_side hy h

private theorem radial_log_bound {A s x y : ℝ} (hA : 0 < A) (hs : 0 < s) (hx : 0 < x) (hy : 0 < y) :
    let R := s*x*y
    R * |Real.log (1+A*R)-Real.log (x^2)| ≤
      A⁻¹+s*(1+|Real.log (A*s)|)*(x^2+y^2) := by
  let R := s*x*y
  let S := x^2+y^2
  let T := A*R
  have Rp : 0 < R := by dsimp [R]; positivity
  have Tp : 0 < T := mul_pos hA Rp
  have li : Real.log (1+T⁻¹) ≤ T⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+T⁻¹)
    linarith
  have lp : 0 ≤ Real.log (1+T⁻¹) := Real.log_nonneg (by linarith [inv_nonneg.mpr Tp.le])
  have L : Real.log (1+T) = Real.log (1+T⁻¹)+Real.log T := by
    rw [← Real.log_mul (by positivity : 1+T⁻¹ ≠ 0) Tp.ne']
    congr 1
    field_simp
    ring
  have LogT : Real.log T = Real.log (A*s)+Real.log x+Real.log y := by
    have E : T = ((A*s)*x)*y := by dsimp [T,R]; ring
    rw [E,Real.log_mul (by positivity) hy.ne',Real.log_mul (by positivity) hx.ne']
  have Eq : Real.log (1+A*R)-Real.log (x^2) =
      Real.log (1+T⁻¹)+Real.log (A*s)+(Real.log y-Real.log x) := by
    change Real.log (1+T)-Real.log (x^2) = _
    rw [L,LogT,Real.log_pow]
    norm_num
    ring
  have M : R ≤ s*S := by
    have h : x*y ≤ S := by dsimp [S]; nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    dsimp only [R]
    trans s*(x*y)
    · exact le_of_eq (mul_assoc ..)
    · exact mul_le_mul_of_nonneg_left h hs.le
  change R * |Real.log (1+A*R)-Real.log (x^2)| ≤ A⁻¹+s*(1+|Real.log (A*s)|)*S
  rw [Eq]
  calc
    _ ≤ R*(Real.log (1+T⁻¹)+|Real.log (A*s)|+|Real.log y-Real.log x|) := by
      apply mul_le_mul_of_nonneg_left _ Rp.le
      refine (abs_add_le _ _).trans ?_
      have h := abs_add_le (Real.log (1+T⁻¹)) (Real.log (A*s))
      rw [abs_of_nonneg lp] at h
      linarith [h]
    _ = R*Real.log (1+T⁻¹)+R * |Real.log (A*s)|+s*(x*y * |Real.log y-Real.log x|) := by dsimp only [R]; ring
    _ ≤ R*T⁻¹+(s*S) * |Real.log (A*s)|+s*S :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left li Rp.le)
        (mul_le_mul_of_nonneg_right M (abs_nonneg _))) (mul_le_mul_of_nonneg_left (geometric_log_le hx hy) hs.le)
    _ = _ := by
      have Z : R*T⁻¹ = A⁻¹ := by dsimp only [T]; rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ Rp.ne',one_mul]
      rw [Z]
      ring

noncomputable def kernelRate (A B s : ℝ) : ℝ :=
  s*(9*(A+B)+A * |Real.log (A*s)|+B * |Real.log (B*s)|)

/-- An exponential majorant on circles of radius proportional to
the geometric mean. Here `x²` and `y²` are the Gamma variables. -/
theorem doubleKernel_circle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B s x y : ℝ}, 0 < A → 0 < B → 0 < s → 0 < x → 0 < y →
      ∀ {z : ℂ}, ‖z‖ = s*x*y →
        ‖doubleKernel A B (x^2) (y^2) z‖ ≤ C*Real.exp (kernelRate A B s*(x^2+y^2)) := by
  obtain ⟨D,Dp,Dg⟩ := reciprocal_gamma_growth
  refine ⟨D^2*Real.exp 2,by positivity,?_⟩
  intro A B s x y hA hB hs hx hy z hz
  let R := s*x*y
  let S := x^2+y^2
  have Rp : 0 < R := by dsimp [R]; positivity
  have rS : R ≤ s*S := by
    have xy : x*y ≤ S := by dsimp [S]; nlinarith [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
    dsimp only [R]
    nlinarith only [mul_le_mul_of_nonneg_left xy hs.le]
  have W₁ : ‖(A:ℂ)*z‖ = A*R := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hA,hz]
  have W₂ : ‖-((B:ℂ)*z)‖ = B*R := by
    rw [norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hB,hz]
  have estimate {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
      (eq : s*x*y = R) (eqS : x^2+y^2 = S) :
      8*(a*R)+(a*R) * |Real.log (1+a*R)-Real.log (x^2)| ≤
        1+s*(9*a+a * |Real.log (a*s)|)*S := by
    have l := radial_log_bound ha hs hx hy
    dsimp only at l
    rw [eq,eqS] at l
    have q := mul_le_mul_of_nonneg_left l ha.le
    rw [mul_add,mul_inv_cancel₀ ha.ne'] at q
    have T := mul_le_mul_of_nonneg_left rS (show 0 ≤ (8:ℝ)*a by positivity)
    nlinarith only [q,T]
  have f := gammaFactor_growth (X := x^2) Dp Dg ((A:ℂ)*z)
  have g := gammaFactor_growth (X := y^2) Dp Dg (-((B:ℂ)*z))
  rw [W₁] at f
  rw [W₂] at g
  have F := f.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (estimate hA hx hy rfl rfl)) Dp.le)
  have G := g.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (estimate hB hy hx (by dsimp [R]; ring) (by dsimp [S]; ring))) Dp.le)
  rw [doubleKernel,norm_mul]
  refine (mul_le_mul F G (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.exp_add,← pow_two,mul_assoc (D^2),← Real.exp_add]
  congr 2
  dsimp [kernelRate,S]
  ring

end GLZ.ExteriorGamma
