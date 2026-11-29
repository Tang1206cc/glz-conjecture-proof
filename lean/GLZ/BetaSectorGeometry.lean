module

public import GLZ.BetaMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A disk containing both inverse branches of the normalized Beta profile.
Its circular boundary and its vertical dividing line avoid the target sector. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set
open scoped ComplexConjugate

noncomputable def betaSectorFun (g : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((g:ℂ)*z)*(1-z^2)

noncomputable def betaSectorTarget (g : ℝ) (t : ℂ) : ℂ :=
  Complex.exp ((betaPeak g:ℂ)-t)

def betaTimeSector : Set ℂ := {t | 0 < t.re ∧ |t.im| < (11/10)*t.re}

theorem betaTimeSector_open : IsOpen betaTimeSector :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs (continuous_re.const_mul _))

theorem betaTimeSector_convex : Convex ℝ betaTimeSector := by
  intro x hx y hy a b ha hb hsum
  have hx₀ : 0 < x.re := hx.1
  have hy₀ : 0 < y.re := hy.1
  have hx₁ : |x.im| < (11/10)*x.re := hx.2
  have hy₁ : |y.im| < (11/10)*y.re := hy.2
  change 0 < (a • x+b • y).re ∧ |(a • x+b • y).im| < (11/10)*(a • x+b • y).re
  simp only [add_re,add_im,real_smul,mul_re,mul_im,ofReal_re,ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  have p : 0 < a ∨ 0 < b := by by_contra! h; linarith only [h.1,h.2,hsum]
  rcases p with hp | hp
  · have z := mul_pos hp hx₀
    have q := mul_nonneg hb hy₀.le
    refine ⟨add_pos_of_pos_of_nonneg z q,(abs_add_le _ _).trans_lt ?_⟩
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [mul_lt_mul_of_pos_left hx₁ hp,mul_le_mul_of_nonneg_left hy₁.le hb]
  · have z := mul_nonneg ha hx₀.le
    have q := mul_pos hp hy₀
    refine ⟨add_pos_of_nonneg_of_pos z q,(abs_add_le _ _).trans_lt ?_⟩
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [mul_le_mul_of_nonneg_left hx₁.le ha,mul_lt_mul_of_pos_left hy₁ hp]

theorem betaSectorFun_deriv (g : ℝ) (z : ℂ) :
    HasDerivAt (betaSectorFun g)
      (Complex.exp ((g:ℂ)*z)*((g:ℂ)*(1-z^2)-2*z)) z := by
  have f := (((hasDerivAt_id z).const_mul (g:ℂ)).cexp).mul
    (((hasDerivAt_id z).pow 2).const_sub (1:ℂ))
  convert f using 1
  · rfl
  · norm_num only [Nat.cast_ofNat,Pi.pow_apply,id_eq,one_mul,pow_one]
    ring

theorem betaPeak_bounds {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    betaPeak g ∈ Icc 0 (1/4) := by
  obtain ⟨A,_,E⟩ := betaStationary_spec g
  have H := Real.log_le_sub_one_of_pos A
  have g2 := mul_le_mul_of_nonneg_left hg.2 hg.1
  have g2' : g^2 ≤ 1 := by nlinarith only [g2,hg.2]
  have lo := betaPeak_majorizes (g := g) (z := 0) (by norm_num)
  refine ⟨by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.log_one,mul_zero,zero_add] using lo,?_⟩
  rw [E]
  nlinarith only [H,sq_nonneg (betaStationary g-g/2),g2']

theorem betaSectorFun_at_stationary (g : ℝ) :
    betaSectorFun g (betaStationary g:ℂ) = (Real.exp (betaPeak g):ℂ) := by
  obtain ⟨P,_,E⟩ := betaStationary_spec g
  rw [E,Real.exp_add,Real.exp_log P,betaSectorFun]
  push_cast
  rfl

theorem betaSectorFactor_re_gt {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (2/5:ℝ) < (2+(g:ℂ)*(z+(betaStationary g:ℂ))).re := by
  have q := neg_le_of_abs_le (abs_re_le_norm z |>.trans hz)
  have L : 2+g*betaStationary g = 1+Real.sqrt (1+g^2) := by
    unfold betaStationary
    have e := Real.sq_sqrt (by positivity : 0 ≤ 1+g^2)
    field_simp [(show 1+Real.sqrt (1+g^2) ≠ 0 by positivity)]
    nlinarith only [e]
  have E : 2*g-3/5 < Real.sqrt (1+g^2) := by
    by_cases hp : 0 ≤ 2*g-3/5
    · apply (Real.lt_sqrt hp).mpr
      have q := mul_le_mul_of_nonneg_left hg.2 hg.1
      nlinarith only [q,hg.2]
    · exact (lt_of_not_ge hp).trans_le (Real.sqrt_nonneg _)
  simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    show (2:ℂ).re = (2:ℝ) by norm_num]
  linarith only [L,E,mul_le_mul_of_nonneg_left q hg.1]

theorem betaSectorFun_deriv_ne {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 2) (hs : z ≠ (betaStationary g:ℂ)) : deriv (betaSectorFun g) z ≠ 0 := by
  rw [(betaSectorFun_deriv g z).deriv]
  have E : (g:ℂ)*(1-z^2)-2*z = -(z-(betaStationary g:ℂ))*(2+(g:ℂ)*(z+(betaStationary g:ℂ))) := by
    have e := congrArg Complex.ofReal (betaStationary_spec g).2.1
    push_cast at e
    linear_combination e
  rw [E]
  have p := betaSectorFactor_re_gt hg hz
  refine mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hs)) ?_)
  intro h
  rw [h,zero_re] at p
  norm_num at p

theorem betaSectorTarget_ne_vertical {g : ℝ} {t z : ℂ} (ht : t ∈ betaTimeSector)
    (hz : z.re = betaStationary g) : betaSectorFun g z ≠ betaSectorTarget g t := by
  intro E
  let u := betaStationary g
  have hp : 0 < 1-u^2 := (betaStationary_spec g).1
  have c : (1-z^2).re = 1-u^2+z.im^2 := by
    simp only [pow_two,sub_re,mul_re,one_re,hz,u]
    ring
  have e := congrArg norm E
  unfold betaSectorFun betaSectorTarget at e
  rw [norm_mul,norm_exp,norm_exp] at e
  simp only [mul_re,sub_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hz] at e
  rw [(betaStationary_spec g).2.2,add_sub_assoc,Real.exp_add,
    Real.exp_sub,Real.exp_log hp] at e
  have eq : ‖1-z^2‖ = (1-u^2)/Real.exp t.re :=
    mul_left_cancel₀ (Real.exp_pos _).ne' e
  have L := re_le_norm (1-z^2)
  rw [c,eq] at L
  have D := (div_lt_self hp (Real.one_lt_exp_iff.mpr ht.1))
  nlinarith only [D,L,sq_nonneg z.im]

private theorem exp_twenty_one_twentieth_lt_three : Real.exp (21/20) < 3 := by
  rw [show (21/20:ℝ) = 1+1/20 by norm_num,Real.exp_add]
  have a := Real.exp_one_lt_d9
  have b := Real.exp_bound_div_one_sub_of_interval (x := (1/20:ℝ)) (by norm_num) (by norm_num)
  exact (mul_lt_mul_of_pos_right a (Real.exp_pos _)).trans_le
    ((mul_le_mul_of_nonneg_left b (by norm_num)).trans (by norm_num))

private theorem exp_five_fourths_lt_sqrt_twenty_one : Real.exp (5/4) < Real.sqrt 21 := by
  rw [show (5/4:ℝ) = 1+1/4 by norm_num,Real.exp_add]
  have a := Real.exp_one_lt_d9
  have b := Real.exp_bound_div_one_sub_of_interval (x := (1/4:ℝ)) (by norm_num) (by norm_num)
  refine (mul_lt_mul_of_pos_right a (Real.exp_pos _)).trans_le
    ((mul_le_mul_of_nonneg_left b (by norm_num)).trans ?_)
  exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem angle_ge_quarter_pi {w : ℂ} (h : max 0 w.re ≤ w.im) (hw : w ≠ 0) :
    Real.pi/4 ≤ w.arg := by
  have i : 0 ≤ w.im := (le_max_left _ _).trans h
  have θ := arg_nonneg_iff.mpr i
  have r := (le_max_right _ _).trans h
  by_contra! C
  have q : w.arg < Real.pi/2 := C.trans (by linarith only [Real.pi_pos])
  have A := Real.strictMonoOn_sin
    (show w.arg ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [θ,Real.pi_pos],q.le⟩)
    (show Real.pi/4 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩) C
  have B := Real.strictAntiOn_cos
    (show w.arg ∈ Icc 0 Real.pi from ⟨θ,Complex.arg_le_pi _⟩)
    (show Real.pi/4 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [Real.pi_pos]⟩) C
  rw [Real.sin_pi_div_four,Complex.sin_arg] at A
  rw [Real.cos_pi_div_four,Complex.cos_arg hw] at B
  exact (not_lt_of_ge (div_le_div_of_nonneg_right r (norm_nonneg w))) (A.trans B)

private theorem polar_betaSectorFun (g : ℝ) (z : ℂ) :
    betaSectorFun g z = (‖betaSectorFun g z‖:ℂ)*
      Complex.exp (((arg (1-z^2)+g*z.im:ℝ):ℂ)*I) := by
  have e : (g:ℂ)*z = (g*z.re:ℝ)+(g*z.im:ℝ)*I := by
    apply Complex.ext <;> simp [add_re,add_im,mul_re,mul_im]
  unfold betaSectorFun
  rw [norm_mul,norm_exp,show (((g:ℂ)*z)).re = g*z.re by simp [mul_re],e,Complex.exp_add,← ofReal_exp]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (1-z^2)]
  rw [ofReal_mul,ofReal_add,add_mul,Complex.exp_add]
  simp only [ofReal_mul]
  ring

private theorem betaSectorFun_ne_target_upper {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {t z : ℂ} (ht : t ∈ betaTimeSector) (hz : ‖z‖ = 2) (hy : 0 ≤ z.im) :
    betaSectorFun g z ≠ betaSectorTarget g t := by
  intro E
  let x := -z.re
  let y := z.im
  let w := 1-z^2
  let P := betaPeak g
  have hx : |x| ≤ 2 := by simpa only [x,abs_neg,hz] using abs_re_le_norm z
  have R : x^2+y^2 = 4 := by
    have h := Complex.sq_norm z
    rw [hz,normSq_apply] at h
    unfold x y
    nlinarith only [h]
  have wr : w.re = 5-2*x^2 := by
    unfold w x
    simp only [pow_two,sub_re,mul_re,one_re]
    have r : (-z.re)^2+z.im^2 = 4 := R
    nlinarith only [r]
  have wi : w.im = 2*x*y := by unfold w x y; simp [pow_two,sub_im,mul_im]; ring
  have W₂ : ‖w‖^2 = 25-4*x^2 := by
    rw [Complex.sq_norm,normSq_apply,← sq,← sq,wr,wi]
    linear_combination (4*x^2)*R
  have N : 3 ≤ ‖w‖ := by
    have Q := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs] at Q
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg w)).mp (by nlinarith only [W₂,Q])
  have Wp : 0 < ‖w‖ := (by norm_num : (0:ℝ) < 3).trans_le N
  have Wn : w ≠ 0 := norm_pos_iff.mp Wp
  have NR := congrArg norm E
  unfold betaSectorFun betaSectorTarget at NR
  rw [norm_mul,norm_exp,norm_exp] at NR
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re] at NR
  rw [show z.re = -x by simp [x],mul_neg] at NR
  change Real.exp (-(g*x))*‖w‖ = Real.exp (P-t.re) at NR
  have M : ‖w‖ = Real.exp (P-t.re+g*x) := by
    rw [Real.exp_add,← NR,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have hp : P ≤ 1/4 := (betaPeak_bounds hg).2
  have tr : 0 < t.re := ht.1
  have xU : x ≤ 2 := (le_abs_self x).trans hx
  have gx : g*x ≤ 2 := (mul_le_mul_of_nonneg_left xU hg.1).trans (by linarith only [hg.2])
  have cut : t.re < 6/5 := by
    by_contra! Q
    have U : P-t.re+g*x ≤ 21/20 := by linarith only [hp,Q,gx]
    rw [M] at N
    exact (not_lt_of_ge N) ((Real.exp_le_exp.mpr U).trans_lt exp_twenty_one_twentieth_lt_three)
  have X : 1 < x := by
    by_contra! Q
    have gX : g*x ≤ 1 := (mul_le_mul_of_nonneg_left Q hg.1).trans (by simpa only [mul_one] using hg.2)
    rcases le_or_gt x 0 with xn | xp
    · have U : P-t.re+g*x ≤ 21/20 := by linarith only [hp,tr,mul_nonpos_of_nonneg_of_nonpos hg.1 xn]
      rw [M] at N
      exact (not_lt_of_ge N) ((Real.exp_le_exp.mpr U).trans_lt exp_twenty_one_twentieth_lt_three)
    · have x₂ := (pow_le_pow_left₀ xp.le Q 2).trans_eq (one_pow 2)
      have VN : Real.sqrt 21 ≤ ‖w‖ := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
        (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]; linarith only [W₂,x₂])
      rw [M] at VN
      exact (not_lt_of_ge VN) ((Real.exp_le_exp.mpr (by linarith only [hp,gX,tr])).trans_lt
        exp_five_fourths_lt_sqrt_twenty_one)
  have LB : (4/5:ℝ) < g*x := by
    have q : 21/20 < P-t.re+g*x := by
      apply Real.exp_lt_exp.mp
      rw [← M]
      exact exp_twenty_one_twentieth_lt_three.trans_le N
    linarith only [q,hp,tr]
  have yU : y < 7/4 := by
    by_contra! Q
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/4) Q 2
    have x₂ := pow_lt_pow_left₀ X (by norm_num : (0:ℝ) ≤ 1) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [q,x₂,R]
  have y₀ : 0 ≤ y := hy
  have w₀ : 0 ≤ w.im := by rw [wi]; positivity
  let θ := w.arg+g*y
  have hi : θ < 2*Real.pi-33/25 := by
    have gy : g*y ≤ y := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hg.2 y₀
    unfold θ
    linarith only [Complex.arg_le_pi w,gy,yU,Real.pi_gt_d2]
  have lo : 33/25 < θ := by
    rcases le_or_gt 0 w.re with p | p
    · have x₂ : x^2 ≤ 5/2 := by linarith only [wr,p]
      have y₂ : 3/2 ≤ y^2 := by linarith only [R,x₂]
      have yL : (3/4)*x ≤ y := by
        apply (sq_le_sq₀ (by positivity) y₀).mp
        rw [mul_pow]
        nlinarith only [x₂,y₂]
      have M : w.re ≤ w.im := by
        rw [wr,wi]
        have x₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) X.le 2
        have e : (x^2-1)*(3-x^2) ≥ 0 := mul_nonneg (by simpa only [one_pow,sub_nonneg] using x₁)
          (by linarith only [x₂])
        have e' : x^2*y^2 = (x^2-1)*(3-x^2)+3 := by linear_combination x^2*R
        have T : 3 ≤ 2*x*y := by
          apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
          rw [mul_pow,mul_pow]
          linarith only [e,e']
        norm_num only [one_pow] at x₁
        linarith only [x₁,T]
      have A := angle_ge_quarter_pi (max_le w₀ M) Wn
      have B := mul_le_mul_of_nonneg_left yL hg.1
      unfold θ
      linarith only [A,B,LB,Real.pi_gt_d2]
    · have a : Real.pi/2 ≤ w.arg := by
        by_contra! h
        rcases Complex.arg_lt_pi_div_two_iff.mp h with h | h | h
        · exact (not_lt_of_ge h.le) p
        · exact (not_lt_of_ge w₀) h
        · rw [h,zero_re] at p; exact (lt_irrefl _ p)
      unfold θ
      linarith only [a,mul_nonneg hg.1 y₀,Real.pi_gt_d2]
  have ti : |t.im| < 33/25 := ht.2.trans (by linarith only [cut] : (11/10)*t.re < 33/25)
  have cos_small : Real.cos (33/25) < Real.cos t.im := by
    have C := Real.strictAntiOn_cos
      (show |t.im| ∈ Icc 0 Real.pi from ⟨abs_nonneg _,ti.le.trans (by linarith only [Real.pi_gt_d2])⟩)
      (show (33/25:ℝ) ∈ Icc 0 Real.pi from ⟨by norm_num,by linarith only [Real.pi_gt_d2]⟩) ti
    simpa only [Real.cos_abs] using C
  have cos_large : Real.cos θ < Real.cos (33/25) := by
    rcases le_or_gt θ Real.pi with h | h
    · exact Real.strictAntiOn_cos ⟨by norm_num,by linarith only [Real.pi_gt_d2]⟩
        ⟨by linarith only [lo],h⟩ lo
    · have h' : 33/25 < 2*Real.pi-θ := by linarith only [hi]
      have C := Real.strictAntiOn_cos
        (show (33/25:ℝ) ∈ Icc 0 Real.pi from ⟨by norm_num,by linarith only [Real.pi_gt_d2]⟩)
        (show 2*Real.pi-θ ∈ Icc 0 Real.pi from ⟨by linarith only [h'],by linarith only [h]⟩) h'
      simpa only [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,one_mul,zero_mul,add_zero] using C
  have E₀ : betaSectorTarget g t = (Real.exp (P-t.re):ℂ)*Complex.exp (-(t.im:ℂ)*I) := by
    unfold betaSectorTarget P
    rw [ofReal_exp,← Complex.exp_add,ofReal_sub]
    congr 1
    apply Complex.ext <;> simp [add_re,add_im,sub_re,sub_im,mul_re,mul_im]
  have n : ‖betaSectorFun g z‖ = Real.exp (P-t.re) := by rw [E,betaSectorTarget,norm_exp,sub_re,ofReal_re]
  rw [polar_betaSectorFun,n,E₀] at E
  have eq := mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) E
  change Complex.exp ((θ:ℂ)*I) = _ at eq
  have C := congrArg Complex.re eq
  rw [← ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,← ofReal_cos,← ofReal_cos,
    ← ofReal_sin,← ofReal_sin] at C
  simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,Real.cos_neg] at C
  exact (cos_large.trans cos_small).ne C

theorem betaSectorFun_ne_target_boundary {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {t z : ℂ} (ht : t ∈ betaTimeSector) (hz : ‖z‖ = 2) : betaSectorFun g z ≠ betaSectorTarget g t := by
  rcases le_or_gt 0 z.im with h | h
  · exact betaSectorFun_ne_target_upper hg ht hz h
  · intro E
    have H : conj t ∈ betaTimeSector := by
      simpa only [betaTimeSector,mem_ofPred_eq,conj_re,conj_im,abs_neg] using ht
    apply betaSectorFun_ne_target_upper hg H (by simpa only [norm_conj] using hz)
      (show 0 ≤ (conj z).im by simpa only [conj_im] using neg_nonneg.mpr h.le)
    have F := congrArg conj E
    simpa only [betaSectorFun,betaSectorTarget,map_mul,map_sub,map_pow,map_one,← Complex.exp_conj,
      conj_ofReal] using F

end GLZ.WaveNodes
