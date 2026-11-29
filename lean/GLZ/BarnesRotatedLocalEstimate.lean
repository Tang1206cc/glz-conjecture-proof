module

public import GLZ.BarnesContourGeometry
public import GLZ.AiryContourError

/-! On the local rotated segment the quadratic term is real. Pairing
opposite points removes the linear contribution of the cubic term. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.PositivePhase

private theorem norm_cosh_sub_one_le (w : ℂ) : ‖Complex.cosh w-1‖ ≤ ‖w‖^2*Real.exp ‖w‖ := by
  have f (z : ℂ) : ‖Complex.exp z-(1+z)‖ ≤ ‖z‖^2*Real.exp ‖z‖ := by
    have x := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    simpa [Finset.sum_range_succ,Nat.factorial] using x
  have e : Complex.cosh w-1 =
      (1/2:ℂ)*((Complex.exp w-(1+w))+(Complex.exp (-w)-(1+(-w)))) := by
    unfold Complex.cosh
    ring
  rw [e,norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  have h := f (-w)
  rw [norm_neg] at h
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (f w) h)) (by norm_num)).trans_eq
    (by ring)

theorem barnes_rotated_local_pointwise {z v : ℂ} (hv : ‖v‖ = 1) (hs : z*v^2 = (‖z‖:ℂ))
    {b x : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hx : |x| ≤ 3/4) :
    let R := ‖z‖
    let w := v*(x:ℂ)
    let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
    ‖(F w+F (-w))/2-(Real.exp (-R*x^2/2):ℂ)‖ ≤
      ((9/200)*R*x^4+(81/2500)*R^2*x^6)*Real.exp (-R*x^2/3) := by
  let R := ‖z‖
  let w := v*(x:ℂ)
  let O := Complex.sinh w-w
  let C := Complex.cosh w-1
  let X := -z*C
  let Y := ((-R*x^2/2:ℝ):ℂ)
  let V := z*(b:ℂ)*O
  let J := -(R*x^2)/3
  let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
  have R₀ : 0 ≤ R := norm_nonneg _
  have N : ‖w‖ = |x| := by unfold w; rw [norm_mul,hv,one_mul,norm_real,Real.norm_eq_abs]
  have wn : ‖w‖ ≤ 3/4 := N.trans_le hx
  have P : z*(w^2/2) = ((R*x^2/2:ℝ):ℂ) := by
    unfold w
    rw [mul_pow,mul_div_assoc,← mul_assoc,hs]
    push_cast
    ring
  have e : X-Y = -z*(C-w^2/2) := by
    have E : Y = -(z*(w^2/2)) := by rw [P]; unfold Y; push_cast; ring
    rw [E]
    unfold X
    ring
  have n : ‖X-Y‖ ≤ (9/200)*R*x^4 := by
    rw [e,norm_mul,norm_neg]
    have p := norm_cosh_sub_quadratic wn
    rw [N,show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs] at p
    change ‖C-w^2/2‖ ≤ (9/200)*(x^2)^2 at p
    exact (mul_le_mul_of_nonneg_left p R₀).trans_eq (by ring)
  have nv : ‖V‖ ≤ (9/50)*R*|x|^3 := by
    unfold V O
    rw [norm_mul,norm_mul,norm_real,Real.norm_of_nonneg hb.1]
    have p := norm_sinh_sub_linear wn
    rw [N] at p
    have q := mul_le_mul (mul_le_mul_of_nonneg_left hb.2 R₀) p (norm_nonneg _) (mul_nonneg R₀ zero_le_one)
    exact q.trans_eq (by ring)
  have nx : X.re ≤ -R*x^2/2+(9/200)*R*x^4 := by
    have p := (re_le_norm (X-Y)).trans n
    rw [sub_re] at p
    change X.re-(-R*x^2/2) ≤ _ at p
    linarith only [p]
  have mx : X.re+‖V‖ ≤ J := by
    have u := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at u
    have up := mul_le_mul_of_nonneg_right u (show 0 ≤ R*x^2 by positivity)
    have v := mul_le_mul_of_nonneg_left hx (show 0 ≤ R*x^2 by positivity)
    have e : |x|^3 = x^2*|x| := by rw [pow_succ,sq_abs]
    rw [e] at nv
    unfold J
    nlinarith only [nx,nv,up,v,mul_nonneg R₀ (sq_nonneg x)]
  have my : Y.re ≤ J := by
    change -R*x^2/2 ≤ -(R*x^2)/3
    nlinarith only [mul_nonneg R₀ (sq_nonneg x)]
  have A : ‖Complex.exp X-Complex.exp Y‖ ≤ Real.exp J*((9/200)*R*x^4) :=
    (norm_exp_sub_exp_le ((le_add_of_nonneg_right (norm_nonneg V)).trans mx) my).trans
      (mul_le_mul_of_nonneg_left n (Real.exp_pos _).le)
  have B : ‖Complex.exp X*(Complex.cosh V-1)‖ ≤ Real.exp J*((81/2500)*R^2*x^6) := by
    rw [norm_mul,norm_exp]
    refine (mul_le_mul_of_nonneg_left (norm_cosh_sub_one_le V) (Real.exp_pos _).le).trans ?_
    have q := pow_le_pow_left₀ (norm_nonneg V) nv 2
    have e : ((9/50)*R*|x|^3)^2 = (81/2500)*R^2*x^6 := by
      rw [mul_pow,mul_pow,← pow_mul,show (3:ℕ)*2 = 2*3 by decide,pow_mul,sq_abs]
      ring
    rw [e] at q
    calc
      _ = Real.exp (X.re+‖V‖)*‖V‖^2 := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr mx) q (sq_nonneg _) (Real.exp_pos _).le
  have eq : (F w+F (-w))/2 = Complex.exp X*Complex.cosh V := by
    have p : F w = Complex.exp (X+(-V)) := by
      unfold F complexBarnesAction X V C O
      congr 1
      ring
    have q : F (-w) = Complex.exp (X+V) := by
      unfold F complexBarnesAction X V C O
      rw [Complex.cosh_neg,Complex.sinh_neg]
      congr 1
      ring
    rw [p,q,Complex.exp_add,Complex.exp_add,show Complex.cosh V =
      (Complex.exp V+Complex.exp (-V))/2 from rfl]
    ring
  change ‖(F w+F (-w))/2-(Real.exp (-R*x^2/2):ℂ)‖ ≤ _
  rw [eq,show (Real.exp (-R*x^2/2):ℂ) = Complex.exp Y from ofReal_exp _,
    show Complex.exp X*Complex.cosh V-Complex.exp Y =
      (Complex.exp X-Complex.exp Y)+Complex.exp X*(Complex.cosh V-1) by ring]
  exact (norm_add_le _ _).trans ((add_le_add A B).trans_eq (by
    change Real.exp J*((9/200)*R*x^4)+Real.exp J*((81/2500)*R^2*x^6) =
      ((9/200)*R*x^4+(81/2500)*R^2*x^6)*Real.exp (-R*x^2/3)
    rw [show J = -R*x^2/3 by unfold J; ring]
    ring))

end GLZ.WaveNodes
