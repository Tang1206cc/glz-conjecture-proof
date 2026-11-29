module

public import GLZ.SaddleRayBranches
public import GLZ.SaddleQuadratic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Beyond the local inverse disk, the two hyperbolic factors of the
saddle derivative furnish a uniform bound on the inverse Jacobian. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

private theorem sin_half_ge_seventh {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ 3*Real.pi/2) :
    s/7 ≤ Real.sin (s/2) := by
  have pp := Real.pi_pos
  let x := s/(3*Real.pi/2)
  have xp : 0 ≤ x := by unfold x; positivity
  have x₁ : x ≤ 1 := (div_le_one (by positivity)).mpr hS
  have L := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,pp.le⟩)
    (show 3*Real.pi/4 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [pp]⟩)
    (sub_nonneg.mpr x₁) xp (show 1-x+x = 1 by ring)
  have e : x*(3*Real.pi/4) = s/2 := by
    unfold x
    field_simp [pp.ne'] <;> ring
  have h : Real.sin (3*Real.pi/4) = Real.sqrt 2/2 := by
    rw [show 3*Real.pi/4 = Real.pi-Real.pi/4 by ring,Real.sin_pi_sub,Real.sin_pi_div_four]
  simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,e,h] at L
  have R : (7/5:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have B : 3*Real.pi ≤ 7*Real.sqrt 2 := by linarith only [Real.pi_lt_d2,R]
  refine le_trans ?_ L
  calc
    s/7 = x*(3*Real.pi/14) := by unfold x; field_simp [pp.ne'] <;> ring
    _ ≤ x*(Real.sqrt 2/2) := mul_le_mul_of_nonneg_left (by linarith only [B]) xp

private theorem norm_sinh_half_ge {v δ : ℝ} (hδ : |δ| ≤ 3*Real.pi/2) :
    ‖(v:ℂ)+(δ:ℂ)*I‖/7 ≤ ‖Complex.sinh (((v:ℂ)+(δ:ℂ)*I)/2)‖ := by
  have eq : (((v:ℂ)+(δ:ℂ)*I)/2) = ((v/2:ℝ):ℂ)+((δ/2:ℝ):ℂ)*I := by
    push_cast
    ring
  have S : |v|/7 ≤ |Real.sinh (v/2)| := by
    have C := (Real.self_le_sinh_iff (x := |v|/2)).mpr (by positivity)
    have d : Real.sinh (|v|/2) = |Real.sinh (v/2)| := by
      rcases le_total 0 v with h | h
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by linarith only [h]))]
      · rw [abs_of_nonpos h,neg_div,Real.sinh_neg,
          abs_of_nonpos (Real.sinh_nonpos_iff.mpr (by linarith only [h]))]
    rw [d] at C
    linarith only [C,abs_nonneg v]
  have T : |δ|/7 ≤ |Real.sin (δ/2)| := by
    have A := sin_half_ge_seventh (abs_nonneg δ) hδ
    have eq : |Real.sin (δ/2)| = Real.sin (|δ|/2) := by
      rcases le_total 0 δ with h | h
      · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith only [h]) (by rw [abs_of_nonneg h] at hδ; linarith only [hδ,Real.pi_pos]))]
      · rw [abs_of_nonpos h,neg_div,Real.sin_neg]
        apply abs_of_nonpos
        have P : 0 ≤ -(δ/2) := by linarith only [h]
        have Q : -(δ/2) ≤ Real.pi := by
          rw [abs_of_nonpos h] at hδ
          linarith only [hδ,Real.pi_pos]
        have Z := Real.sin_nonneg_of_nonneg_of_le_pi P Q
        rw [Real.sin_neg] at Z
        linarith only [Z]
    exact eq ▸ A
  have S₂ := pow_le_pow_left₀ (show 0 ≤ |v|/7 by positivity) S 2
  have T₂ := pow_le_pow_left₀ (show 0 ≤ |δ|/7 by positivity) T 2
  rw [sq_abs,div_pow,sq_abs] at S₂ T₂
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [div_pow,Complex.sq_norm,eq,Complex.sq_norm,normSq_apply,normSq_apply,
    Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,← ofReal_sin,← ofReal_cos,
    ← ofReal_sinh,← ofReal_cosh]
  simp only [mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,
    mul_zero,zero_mul,sub_zero,zero_add,add_zero,one_mul,mul_one]
  have P : (Real.sinh (v/2)*Real.cos (δ/2))^2+
      (Real.cosh (v/2)*Real.sin (δ/2))^2 = (Real.sinh (v/2))^2+(Real.sin (δ/2))^2 := by
    calc
      _ = (Real.sinh (v/2))^2*((Real.sin (δ/2))^2+(Real.cos (δ/2))^2)+
          ((Real.cosh (v/2))^2-(Real.sinh (v/2))^2)*(Real.sin (δ/2))^2 := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,Real.cosh_sq_sub_sinh_sq,mul_one,one_mul]
  nlinarith only [P,S₂,T₂]

private theorem cosh_sub_cos (z : ℂ) (β : ℝ) :
    Complex.cosh z-(Real.cos β:ℂ) =
      2*Complex.sinh ((z+(β:ℂ)*I)/2)*Complex.sinh ((z-(β:ℂ)*I)/2) := by
  let x := (z+(β:ℂ)*I)/2
  let y := (z-(β:ℂ)*I)/2
  have a : x+y = z := by unfold x y; ring
  have b : x-y = (β:ℂ)*I := by unfold x y; ring
  have E : Complex.cosh (x+y)-Complex.cosh (x-y) =
      2*Complex.sinh x*Complex.sinh y := by rw [Complex.cosh_add,Complex.cosh_sub]; ring
  rw [a,b,Complex.cosh_mul_I,← ofReal_cos] at E
  exact E

private theorem saddleRayPoint_far {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (right : Bool) (ht : 0 < t)
    (cut : β^2*Real.sin β ≤ 4*‖saddleValue W β‖*t) :
    (2/5)*β ≤ ‖saddleRayPoint hW hβ right t-(β:ℂ)*I‖ := by
  let z := saddleRayPoint hW hβ right t
  let C := saddleValue W β
  let w := (z-(β:ℂ)*I)/(β:ℂ)
  let a := β^2*Real.sin β
  have ap : 0 < a := mul_pos (pow_pos hβ.1 2) (Real.sin_pos_of_pos_of_lt_pi
    hβ.1 (by linarith only [hβ.2,Real.pi_pos]))
  have zn : (β:ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.1.ne'
  have wz : (β:ℂ)*I+(β:ℂ)*w = z := by unfold w; field_simp [zn] <;> ring
  by_contra! q
  change ‖z-(β:ℂ)*I‖ < (2/5)*β at q
  have wn : ‖w‖ < 2/5 := by
    unfold w
    rw [norm_div,Complex.norm_of_nonneg hβ.1.le,div_lt_iff₀ hβ.1]
    exact q
  have F : ‖saddleQuadratic β w‖ ≤ 7/5 := by
    have B := (saddleQuadratic_disk_bounds hβ (wn.le.trans (by norm_num))).1
    have E := norm_add_le (saddleQuadratic β w-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at E
    linarith only [E,B]
  have E := congrArg norm (saddleParameter_quadratic (W := W) hβ w)
  rw [wz,saddleRayPoint_exact hW hβ right ht,
    show C*((1+t:ℝ):ℂ)-C = C*(t:ℂ) by push_cast; ring,
    norm_mul,Complex.norm_of_nonneg ht.le,norm_mul,norm_mul,norm_pow,
    Complex.norm_of_nonneg ap.le] at E
  have b : ‖w‖^2 ≤ (4/25:ℝ) := (pow_le_pow_left₀ (norm_nonneg w) wn.le 2).trans_eq (by norm_num)
  have Q := mul_le_mul b F (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/25)
  have Z := mul_le_mul_of_nonneg_left Q ap.le
  change a ≤ 4*‖C‖*t at cut
  change ‖C‖*t = a*‖w‖^2*‖saddleQuadratic β w‖ at E
  nlinarith only [cut,E,Z,ap]

theorem saddleRayJacobian_tail {W β t : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (ht : 0 < t)
    (cut : β^2*Real.sin β ≤ 4*‖saddleValue W β‖*t) :
    ‖deriv (saddleRayPoint hW hβ true) t-deriv (saddleRayPoint hW hβ false) t‖ ≤
      62*‖saddleValue W β‖/β^2 := by
  let C := saddleValue W β
  let B := (8/245:ℝ)*β^2
  have Bp : 0 < B := mul_pos (by norm_num) (pow_pos hβ.1 _)
  have bound (right : Bool) : ‖deriv (saddleRayPoint hW hβ right) t‖ ≤ ‖C‖/B := by
    let v := saddleRayReal hW hβ right t
    let δ := saddleGraphAngle W β v
    let z := saddleRayPoint hW hβ right t
    have zd : z = (v:ℂ)+(δ:ℂ)*I := rfl
    have H : δ ∈ Ioo 0 Real.pi := saddleGraphAngle_mem hW hβ
    have dp : |δ+β| ≤ 3*Real.pi/2 := by
      rw [abs_of_nonneg (by linarith only [H.1,hβ.1])]
      linarith only [H.2,hβ.2]
    have dm : |δ-β| ≤ 3*Real.pi/2 := abs_le.mpr
      ⟨by linarith only [H.1,hβ.2,Real.pi_pos],by linarith only [H.2,hβ.1,Real.pi_pos]⟩
    have p : ‖z+(β:ℂ)*I‖/7 ≤ ‖Complex.sinh ((z+(β:ℂ)*I)/2)‖ := by
      rw [show z+(β:ℂ)*I = (v:ℂ)+((δ+β:ℝ):ℂ)*I by rw [zd,ofReal_add]; ring]
      exact norm_sinh_half_ge dp
    have n : ‖z-(β:ℂ)*I‖/7 ≤ ‖Complex.sinh ((z-(β:ℂ)*I)/2)‖ := by
      rw [show z-(β:ℂ)*I = (v:ℂ)+((δ-β:ℝ):ℂ)*I by rw [zd,ofReal_sub]; ring]
      exact norm_sinh_half_ge dm
    have sp : β ≤ ‖z+(β:ℂ)*I‖ := by
      have q := im_le_norm (z+(β:ℂ)*I)
      rw [zd] at q ⊢
      simp only [add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        mul_one,add_zero,zero_add] at q
      linarith only [q,H.1]
    have sn := saddleRayPoint_far hW hβ right ht cut
    have P := (div_le_div_of_nonneg_right sp (by norm_num : (0:ℝ) ≤ 7)).trans p
    have N := (div_le_div_of_nonneg_right sn (by norm_num : (0:ℝ) ≤ 7)).trans n
    have K := mul_le_mul P N (by have p := hβ.1; positivity) (norm_nonneg _)
    have D : B ≤ ‖2*I*((Real.cos β:ℂ)-Complex.cosh z)‖ := by
      rw [norm_mul,norm_mul,norm_I,show ‖(2:ℂ)‖ = 2 by norm_num,mul_one,norm_sub_rev,
        cosh_sub_cos,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
      unfold B
      nlinarith only [K]
    rw [(saddleRayPoint_deriv hW hβ right ht).deriv,norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg C) Bp D
  have q := norm_sub_le (deriv (saddleRayPoint hW hβ true) t) (deriv (saddleRayPoint hW hβ false) t)
  refine q.trans ((add_le_add (bound true) (bound false)).trans ?_)
  have βp : 0 < β^2 := pow_pos hβ.1 _
  rw [show ‖C‖/B+‖C‖/B = (245/4)*‖C‖/β^2 by unfold B; field_simp [βp.ne'] <;> ring]
  exact div_le_div_of_nonneg_right (by nlinarith only [norm_nonneg C]) βp.le

end GLZ.PositivePhase
