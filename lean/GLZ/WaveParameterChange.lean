module

public import GLZ.WaveParameterPath

/-! Pointwise variation of the normalized amplitude on a logarithmic
parameter interval. Each hypergeometric term is compared before summing. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

private noncomputable def ratioAt (r x u : ℝ) (k n : ℕ) : ℂ :=
  let b := Real.exp u
  let q := parameterArgument r x u k
  ((b*r:ℝ)*q^2)/(((n:ℂ)+1)*(1+((b:ℂ)+1)*q+n))

private theorem ratio_derivative {r x u H : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hH : 8 ≤ H) (hw : H ≤ logScale (Real.exp u) r) (k n : ℕ) :
    ∃ d : ℂ, HasDerivAt (fun t => ratioAt r x t k n) d u ∧
      ‖d‖ ≤ 3*‖ratioAt r x u k n‖ := by
  let b (t : ℝ) : ℂ := Complex.ofReal (Real.exp t)
  let q (t : ℝ) := parameterArgument r x t k
  let v := argumentRate r u k
  let a (t : ℝ) := b t*(r:ℂ)*(q t)^2
  let z (t : ℝ) := (b t+1)*q t
  let d (t : ℝ) := 1+z t+(n:ℂ)
  let nC := (n:ℂ)+1
  have Hpos : 0 < H := by linarith
  have hq : 0 < (q u).re := parameterArgument_re_pos hx (Hpos.trans_le hw) k
  have hp : 0 < (Real.exp u+1) := by positivity
  have zp : 0 < (z u).re := by
    simpa only [z,b,mul_re,add_re,add_im,ofReal_re,ofReal_im,one_re,one_im,add_zero,zero_mul,sub_zero]
      using mul_pos hp hq
  have dd : 0 < (d u).re := by
    simp only [d,add_re,one_re,natCast_re]
    positivity
  have dn : d u ≠ 0 := fun e => dd.ne' (by rw [e,zero_re])
  have bn : b u+1 ≠ 0 := by
    have e : 0 < (b u+1).re := by simpa only [b,add_re,ofReal_re,one_re] using hp
    exact fun h => e.ne' (by rw [h,zero_re])
  have I : H⁻¹ ≤ (1/8:ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hH
  have vn : ‖v‖ ≤ (1/8:ℝ) := (argumentRate_norm_le Hpos hw k).trans I
  have bD : HasDerivAt b (b u) u := (Real.hasDerivAt_exp u).ofReal_comp
  have qD : HasDerivAt q (q u*v) u := parameterArgument_derivative hr x u k
  have aD : HasDerivAt a (a u*(1+2*v)) u := by
    convert (bD.mul_const (r:ℂ)).mul (qD.pow 2) using 1
    simp only [a,Pi.pow_apply]
    ring
  let w := b u/(b u+1)+v
  have zD : HasDerivAt z (z u*w) u := by
    convert (bD.add_const 1).mul qD using 1
    dsimp only [z,w]
    field_simp [bn]
  have dD : HasDerivAt d (z u*w) u := (zD.const_add 1).add_const _
  have eq : (fun t => ratioAt r x t k n) = fun t => (a t/d t)/nC := by
    funext t
    dsimp only [ratioAt,a,b,q,d,z,nC]
    rw [ofReal_mul,div_div,mul_comm ((1:ℂ)+(Complex.ofReal (Real.exp t)+1)*
        parameterArgument r x t k+(n:ℂ)) ((n:ℂ)+1)]
  let s := (1+2*v)-(z u/d u)*w
  have R : HasDerivAt (fun t => ratioAt r x t k n) (ratioAt r x u k n*s) u := by
    rw [eq]
    convert (aD.div dD dn).div_const nC using 1
    rw [congrFun eq u]
    dsimp only [s]
    have nz : nC ≠ 0 := by
      have p : 0 < nC.re := by simp only [nC,add_re,natCast_re,one_re]; positivity
      exact fun e => p.ne' (by rw [e,zero_re])
    field_simp [dn,nz]
  refine ⟨_,R,?_⟩
  have bn1 : ‖b u/(b u+1)‖ ≤ 1 := by
    have g : b u/(b u+1) = Complex.ofReal (Real.exp u/(Real.exp u+1)) := by
      dsimp only [b]
      rw [ofReal_div,ofReal_add,ofReal_one]
    rw [g,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_one hp).mpr (by linarith)
  have wn : ‖w‖ ≤ 1+1/8 := (norm_add_le _ _).trans (add_le_add bn1 vn)
  have zz : ‖z u/d u‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr dn)]
    have e : d u = z u+((n+1:ℝ):ℂ) := by dsimp [d]; push_cast; ring
    rw [e]
    exact norm_ofReal_add_le zp.le (by positivity)
  have uv : ‖1+2*v‖ ≤ 1+2*(1/8:ℝ) := calc
    _ ≤ ‖(1:ℂ)‖+‖(2:ℂ)*v‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one,norm_mul,norm_ofNat]; linarith
  have sn : ‖s‖ ≤ 3 := calc
    _ ≤ ‖1+2*v‖+‖z u/d u‖*‖w‖ := by
      simpa only [norm_mul] using norm_sub_le (1+2*v) ((z u/d u)*w)
    _ ≤ _ := by linarith [mul_le_mul zz wn (norm_nonneg _) zero_le_one]
  rw [norm_mul,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left sn (norm_nonneg _)

private theorem hyperTerm_change_derivative {r x u H : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hH : 8 ≤ H) (hw : H ≤ logScale (Real.exp u) r) (k n : ℕ) :
    let R := r*(x/H)
    ∃ d : ℂ, HasDerivAt (fun t => hyperTerm (Real.exp t) r (parameterArgument r x t k) n) d u ∧
      ‖d‖ ≤ 3*(n:ℝ)*(R^n/(n.factorial:ℝ)) := by
  let R := r*(x/H)
  have Hp : 0 < H := by linarith
  have rpos : 0 ≤ R := by dsimp [R]; positivity
  let q (t : ℝ) := parameterArgument r x t k
  have qp : 0 < (q u).re := parameterArgument_re_pos hx (Hp.trans_le hw) k
  have qn : ‖q u‖ ≤ x/H := parameterArgument_norm_le hx Hp hw k
  have qC : ContinuousAt q u := (parameterArgument_derivative hr x u k).continuousAt
  have O : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have ev : ∀ᶠ t in nhds u, 0 < (q t).re := qC.preimage_mem_nhds (O.mem_nhds qp)
  have B (j : ℕ) : ‖hyperTerm (Real.exp u) r (q u) j‖ ≤ R^j/(j.factorial:ℝ) :=
    (norm_hyperTerm_le (Real.exp_pos _) hr.le qp j).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left qn hr.le) _) (by positivity))
  change ∃ d : ℂ, HasDerivAt (fun t => hyperTerm (Real.exp t) r (q t) n) d u ∧
    ‖d‖ ≤ 3*(n:ℝ)*(R^n/(n.factorial:ℝ))
  induction n with
  | zero =>
    refine ⟨0,(hasDerivAt_const u (1:ℂ)).congr_of_eventuallyEq ?_,by simp⟩
    filter_upwards [ev] with t ht
    exact hyperTerm_zero (Real.exp_pos _) _ ht
  | succ n ih =>
    obtain ⟨d,D,b⟩ := ih
    obtain ⟨e,E,c⟩ := ratio_derivative hr hx hH hw k n
    let V := hyperTerm (Real.exp u) r (q u) n
    let U := ratioAt r x u k n
    have Un : ‖U‖ ≤ R/((n:ℝ)+1) :=
      (hyper_ratio_bound (Real.exp_pos _) hr.le qp n).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qn hr.le) (by positivity))
    refine ⟨d*U+V*e,(D.mul E).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [ev] with t ht
      exact hyperTerm_succ (Real.exp_pos _) _ ht n
    · have n0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have A : ‖d*U‖ ≤ (3*(n:ℝ)*(R^n/(n.factorial:ℝ)))*(R/((n:ℝ)+1)) := by
        rw [norm_mul]
        exact mul_le_mul b Un (norm_nonneg _) (by positivity)
      have C : ‖V*e‖ ≤ (R^n/(n.factorial:ℝ))*(3*(R/((n:ℝ)+1))) := by
        rw [norm_mul]
        exact mul_le_mul (B n) (c.trans (mul_le_mul_of_nonneg_left Un (by norm_num)))
          (norm_nonneg _) (by positivity)
      calc
        _ ≤ ‖d*U‖+‖V*e‖ := norm_add_le _ _
        _ ≤ _ := (add_le_add A C).trans_eq (by
          rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
          simp only [div_eq_mul_inv,mul_inv_rev]
          ring)

private theorem exp_summands (R : ℝ) :
    HasSum (fun n : ℕ => R^n/(n.factorial:ℝ)) (Real.exp R) := by
  convert (Real.summable_pow_div_factorial R).hasSum using 1
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

private theorem exp_weighted_summands (R : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)*(R^n/(n.factorial:ℝ))) (R*Real.exp R) := by
  have h := (exp_summands R).mul_left R
  have g : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*(R^(n+1)/((n+1).factorial:ℝ))) (R*Real.exp R) := by
    apply h.congr_fun
    intro n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have np : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [np,show (n.factorial:ℝ) ≠ 0 by positivity]
  simpa using (g.zero_add (f := fun n : ℕ => (n:ℝ)*(R^n/(n.factorial:ℝ))))

theorem hyperFactor_parameter_change {r x u v H : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hH : 8 ≤ H) (huv : u ≤ v) (hw : ∀ t ∈ Icc u v, H ≤ logScale (Real.exp t) r) (k : ℕ) :
    let R := r*(x/H)
    ‖hyperFactor (Real.exp v) r (parameterArgument r x v k)-
      hyperFactor (Real.exp u) r (parameterArgument r x u k)‖ ≤ 3*R*Real.exp R*(v-u) := by
  let R := r*(x/H)
  let f (n : ℕ) (t : ℝ) := hyperTerm (Real.exp t) r (parameterArgument r x t k) n
  have D (n : ℕ) (t : ℝ) (ht : t ∈ Icc u v) :
      DifferentiableAt ℝ (f n) t ∧ ‖deriv (f n) t‖ ≤ 3*(n:ℝ)*(R^n/(n.factorial:ℝ)) := by
    obtain ⟨d,hd,b⟩ := hyperTerm_change_derivative hr hx hH (hw t ht) k n
    exact ⟨hd.differentiableAt,hd.deriv.symm ▸ b⟩
  have nbd (n : ℕ) : ‖f n v-f n u‖ ≤ (3*(v-u))*((n:ℝ)*(R^n/(n.factorial:ℝ))) := by
    have h := (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (D n t ht).1) (fun t ht => (D n t ht).2)
      (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr huv)] at h
    exact h.trans_eq (by ring)
  have T : HasSum (fun n : ℕ => f n v-f n u)
      (hyperFactor (Real.exp v) r (parameterArgument r x v k)-
        hyperFactor (Real.exp u) r (parameterArgument r x u k)) :=
    (hasSum_hyperTerm _).sub (hasSum_hyperTerm _)
  rw [← T.tsum_eq]
  exact (tsum_of_norm_bounded ((exp_weighted_summands R).mul_left (3*(v-u))) nbd).trans_eq (by ring)

end GLZ.WaveNodes
