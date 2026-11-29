module

public import GLZ.BarnesComplexTaylor
public import GLZ.BarnesGaussianNormalized

/-! The short connectors for the rotated Gaussian segment remain in a
uniformly decaying region of the complex Barnes action. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def complexBarnesAction (b : ℝ) (u : ℂ) : ℂ :=
  Complex.cosh u-1+(b:ℂ)*(Complex.sinh u-u)

noncomputable def barnesGaussianDirection (z : ℂ) : ℂ :=
  Complex.exp (-((z.arg/2:ℝ):ℂ)*I)

theorem barnesGaussianDirection_sq {z : ℂ} (hz : 0 < z.re) :
    let v := barnesGaussianDirection z
    ‖v‖ = 1 ∧ z*v^2 = (‖z‖:ℂ) ∧
      z^(1/2:ℂ)*v = (Real.sqrt ‖z‖:ℂ) ∧ 0 ≤ v.re := by
  let v := barnesGaussianDirection z
  let θ := z.arg
  have zn : z ≠ 0 := fun h => hz.ne' (by rw [h,zero_re])
  have R : 0 < ‖z‖ := norm_pos_iff.mpr zn
  have v₀ : ‖v‖ = 1 := by unfold v barnesGaussianDirection; simp [norm_exp,mul_re]
  have v₂ : v^2 = Complex.exp (-(θ:ℂ)*I) := by
    unfold v barnesGaussianDirection
    rw [pow_two,← Complex.exp_add]
    congr 1
    unfold θ
    push_cast
    ring
  have Z : z*v^2 = (‖z‖:ℂ) := by
    rw [v₂,show -(θ:ℂ)*I = -((θ:ℂ)*I) by ring,Complex.exp_neg]
    have e := norm_mul_exp_arg_mul_I z
    calc
      _ = ((‖z‖:ℂ)*Complex.exp ((z.arg:ℂ)*I))*(Complex.exp ((θ:ℂ)*I))⁻¹ :=
        congrArg (fun x => x*(Complex.exp ((θ:ℂ)*I))⁻¹) e.symm
      _ = _ := by rw [show z.arg = θ from rfl,mul_assoc,mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one]
  have L : Complex.log z = ((Real.log ‖z‖:ℝ):ℂ)+(θ:ℂ)*I := by
    apply Complex.ext
    · simp [Complex.log_re,mul_re]
    · simp [Complex.log_im,mul_im,θ]
  have V : z^(1/2:ℂ)*v = (Real.sqrt ‖z‖:ℂ) := by
    rw [Complex.cpow_def_of_ne_zero zn,L]
    unfold v barnesGaussianDirection
    rw [← Complex.exp_add,Real.sqrt_eq_rpow,Real.rpow_def_of_pos R,ofReal_exp]
    congr 1
    unfold θ
    push_cast
    ring
  have S : 0 ≤ v.re := by
    obtain ⟨l,u⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    unfold v barnesGaussianDirection
    simp only [Complex.exp_re,mul_re,mul_im,neg_re,neg_im,ofReal_re,ofReal_im,I_re,I_im,
      zero_mul,mul_zero,sub_zero,neg_zero,one_mul,mul_one,zero_add,add_zero,Real.exp_zero,Real.cos_neg]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith only [l,Real.pi_pos],by linarith only [u,Real.pi_pos]⟩).le
  exact ⟨v₀,Z,V,S⟩

private theorem barnes_connector_powers {z v : ℂ} (hz : 0 < z.re) (hc : (3/10)*‖z‖ ≤ z.re)
    (hv : ‖v‖ = 1) (hs : z*v^2 = (‖z‖:ℂ)) (hp : 0 ≤ v.re) :
    let R := ‖z‖
    let c := z.re/R
    let k := v.re
    (3/10) ≤ c ∧ c ≤ 1 ∧ (4/5) ≤ k ∧ k ≤ 1 ∧
      (z*v).re = R*k ∧ (z*v^2).re = R ∧ (z*v^3).re = R*k ∧ (z*v^4).re = R*c := by
  let R := ‖z‖
  let c := z.re/R
  let k := v.re
  have Rp : 0 < R := hz.trans_le (re_le_norm _)
  have c₀ : 3/10 ≤ c := (le_div_iff₀ Rp).mpr hc
  have c₁ : c ≤ 1 := (div_le_one Rp).mpr (re_le_norm _)
  have k₁ : k ≤ 1 := (re_le_norm _).trans_eq hv
  have vn : v ≠ 0 := by intro e; rw [e,norm_zero] at hv; norm_num at hv
  have vs : normSq v = 1 := by rw [← Complex.sq_norm,hv,one_pow]
  have z₁ : z*v = (R:ℂ)*v⁻¹ := by
    rw [← hs,pow_two,← mul_assoc,mul_assoc (z*v) v v⁻¹,mul_inv_cancel₀ vn,mul_one]
  have m₁ : (z*v).re = R*k := by
    rw [z₁,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re,vs,div_one]
  have m₂ : (z*v^2).re = R := by rw [hs,ofReal_re]
  have m₃ : (z*v^3).re = R*k := by
    rw [pow_succ,← mul_assoc,hs,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have e : (v^2).re = c := by
    have q : z = (R:ℂ)*(v^2)⁻¹ := by
      rw [← hs,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ vn),mul_one]
    have n : normSq (v^2) = 1 := by rw [← Complex.sq_norm,norm_pow,hv,one_pow,one_pow]
    have d := congrArg Complex.re q
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re,n,div_one] at d
    exact ((eq_div_iff Rp.ne').mpr (by linarith only [d])).symm.symm
  have m₄ : (z*v^4).re = R*c := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,← mul_assoc,hs,
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,e]
  have k₀ : (4/5:ℝ) ≤ k := by
    apply (sq_le_sq₀ (by norm_num) hp).mp
    rw [pow_two,mul_re] at e
    have p := normSq_apply v
    rw [vs] at p
    change 3/10 ≤ c at c₀
    nlinarith only [e,p,c₀]
  exact ⟨c₀,c₁,k₀,k₁,m₁,m₂,m₃,m₄⟩

theorem barnesConnector_real_lower {z : ℂ} (hz : 0 < z.re) (hc : (3/10)*‖z‖ ≤ z.re)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) {v : ℂ} (hv : ‖v‖ = 1) (hs : z*v^2 = (‖z‖:ℂ)) (hp : 0 ≤ v.re)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let w := (3/4:ℂ)*((1-(t:ℂ))+(t:ℂ)*v)
    (1/20)*‖z‖ ≤ (z*complexBarnesAction b w).re ∧
      (1/20)*‖z‖ ≤ (z*complexBarnesAction b (-w)).re := by
  let R := ‖z‖
  let c := z.re/R
  let k := v.re
  let s := 1-t
  let w := (3/4:ℂ)*((s:ℂ)+(t:ℂ)*v)
  let P := s^2*c+2*s*t*k+t^2
  let Q := s^3*c+3*s^2*t*k+3*s*t^2+t^3*k
  let U := s^4*c+4*s^3*t*k+6*s^2*t^2+4*s*t^3*k+t^4*c
  have Rp : 0 < R := hz.trans_le (re_le_norm _)
  have s₀ : 0 ≤ s := sub_nonneg.mpr ht.2
  have t₀ : 0 ≤ t := ht.1
  obtain ⟨c₀,c₁,k₀,k₁,p₁,p₂,p₃,p₄⟩ := barnes_connector_powers hz hc hv hs hp
  change 3/10 ≤ c at c₀
  change 4/5 ≤ k at k₀
  change k ≤ 1 at k₁
  change (z*v).re = R*k at p₁
  change (z*v^2).re = R at p₂
  change (z*v^3).re = R*k at p₃
  change (z*v^4).re = R*c at p₄
  have ne : (1-(t:ℂ)) = (s:ℂ) := by unfold s; push_cast; ring
  have zr : z.re = R*c := by unfold c; field_simp [Rp.ne']
  have zn : ‖w‖ ≤ 3/4 := by
    unfold w
    rw [norm_mul,show ‖(3/4:ℂ)‖ = 3/4 by norm_num]
    apply mul_le_of_le_one_right (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_real,norm_real,Real.norm_of_nonneg s₀,Real.norm_of_nonneg t₀,hv,mul_one]
    unfold s
    linarith
  have Q₀ : 0 ≤ Q := by unfold Q; positivity
  have U₀ : 0 ≤ U := by unfold U; positivity
  have Pc : 3/10 ≤ P := by
    have f : (3/10)*(s+t)^2 ≤ P := by
      have a := mul_le_mul_of_nonneg_left c₀ (sq_nonneg s)
      have b := mul_le_mul_of_nonneg_left (show (3/10:ℝ) ≤ k by linarith only [k₀])
        (show 0 ≤ 2*s*t by positivity)
      unfold P
      nlinarith only [a,b,sq_nonneg t]
    simpa only [show s+t = 1 by unfold s; ring,one_pow,mul_one] using f
  have Qp : Q ≤ (3/2)*P := by
    have E : Q ≤ (3/2)*P*(s+t) := by
      apply sub_nonneg.mp
      rw [show (3/2)*P*(s+t)-Q = (1/2)*s^3*c+(3/2)*s^2*t*c+
        s*t^2*(3*k-3/2)+t^3*(3/2-k) by unfold P Q; ring]
      have : 0 ≤ c := by linarith only [c₀]
      have : 0 ≤ 3*k-3/2 := by linarith only [k₀]
      have : 0 ≤ 3/2-k := by linarith only [k₁]
      positivity
    rwa [show s+t = 1 by unfold s; ring,mul_one] at E
  have powers :
      (z*w^2).re = (3/4)^2*R*P ∧ (z*w^3).re = (3/4)^3*R*Q ∧
        (z*w^4).re = (3/4)^4*R*U := by
    have e₂ : z*w^2 = ((3/4:ℝ):ℂ)^2*
        (((s:ℂ)^2)*z+(2*(s:ℂ)*(t:ℂ))*(z*v)+(t:ℂ)^2*(z*v^2)) := by
      unfold w
      push_cast
      ring
    have e₃ : z*w^3 = ((3/4:ℝ):ℂ)^3*
        (((s:ℂ)^3)*z+(3*(s:ℂ)^2*(t:ℂ))*(z*v)+(3*(s:ℂ)*(t:ℂ)^2)*(z*v^2)+(t:ℂ)^3*(z*v^3)) := by
      unfold w
      push_cast
      ring
    have e₄ : z*w^4 = ((3/4:ℝ):ℂ)^4*
        (((s:ℂ)^4)*z+(4*(s:ℂ)^3*(t:ℂ))*(z*v)+(6*(s:ℂ)^2*(t:ℂ)^2)*(z*v^2)+
          (4*(s:ℂ)*(t:ℂ)^3)*(z*v^3)+(t:ℂ)^4*(z*v^4)) := by
      unfold w
      push_cast
      ring
    refine ⟨?_,?_,?_⟩
    · rw [e₂]
      simp only [← ofReal_pow,← ofReal_mul,← ofReal_ofNat,ofReal_re,ofReal_im,
        mul_re,add_re,zero_mul,sub_zero,zr,p₁,p₂]
      unfold P
      ring
    · rw [e₃]
      simp only [← ofReal_pow,← ofReal_mul,← ofReal_ofNat,ofReal_re,ofReal_im,
        mul_re,add_re,zero_mul,sub_zero,zr,p₁,p₂,p₃]
      unfold Q
      ring
    · rw [e₄]
      simp only [← ofReal_pow,← ofReal_mul,← ofReal_ofNat,ofReal_re,ofReal_im,
        mul_re,add_re,zero_mul,sub_zero,zr,p₁,p₂,p₃,p₄]
      unfold U
      ring
  have bound (u : ℂ) (hu : ‖u‖ ≤ 3/4) :
      ‖complexBarnesAction b u-(u^2/2+u^4/24+(b:ℂ)*(u^3/6))‖ ≤
        (3/4:ℝ)^6/700+(3/4:ℝ)^5/100 := by
    have e : complexBarnesAction b u-(u^2/2+u^4/24+(b:ℂ)*(u^3/6)) =
        (Complex.cosh u-1-u^2/2-u^4/24)+(b:ℂ)*(Complex.sinh u-u-u^3/6) := by
      unfold complexBarnesAction
      ring
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_real,Real.norm_of_nonneg hb.1]
    apply add_le_add
    · exact (norm_cosh_sub_quartic hu).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 6) (by norm_num))
    · exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans
        ((norm_sinh_sub_cubic hu).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 5) (by norm_num)))
  have compare (u : ℂ) (hu : ‖u‖ ≤ 3/4)
      (u₂ : (z*u^2).re = (3/4)^2*R*P) (u₄ : (z*u^4).re = (3/4)^4*R*U)
      (u₃ : -((3/4)^3*R*Q) ≤ (z*u^3).re) :
      (1/20)*R ≤ (z*complexBarnesAction b u).re := by
    let p := u^2/2+u^4/24+(b:ℂ)*(u^3/6)
    have r : ‖z*(complexBarnesAction b u-p)‖ ≤ R*((3/4:ℝ)^6/700+(3/4:ℝ)^5/100) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound u hu) Rp.le
    have e := (abs_le.mp ((abs_re_le_norm _).trans r)).1
    rw [mul_sub,sub_re] at e
    have p' : (z*p).re = (z*u^2).re/2+(z*u^4).re/24+b*((z*u^3).re/6) := by
      have E : z*p = ((1/2:ℝ):ℂ)*(z*u^2)+((1/24:ℝ):ℂ)*(z*u^4)+
          ((b/6:ℝ):ℂ)*(z*u^3) := by unfold p; push_cast; ring
      rw [E]
      simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      ring
    rw [p',u₂,u₄] at e
    have q := mul_le_mul_of_nonneg_left u₃ hb.1
    have q' := mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ (3/4)^3*R*Q by positivity)
    have a := mul_le_mul_of_nonneg_left Qp (show 0 ≤ (3/4)^3*R by positivity)
    have c := mul_le_mul_of_nonneg_right Pc Rp.le
    have d := mul_nonneg Rp.le U₀
    nlinarith only [e,q,q',a,c,d,Rp]
  dsimp only
  rw [ne]
  constructor
  · exact compare w zn powers.1 powers.2.2 (by rw [powers.2.1]; exact neg_le_self (by positivity))
  · refine compare (-w) (by rwa [norm_neg]) ?_ ?_ ?_
    · simpa only [neg_sq] using powers.1
    · rw [show (-w)^4 = w^4 by ring]
      exact powers.2.2
    · rw [show (-w)^3 = -w^3 by ring,mul_neg,neg_re,powers.2.1]

end GLZ.WaveNodes
