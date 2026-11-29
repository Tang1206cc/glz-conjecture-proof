module

public import GLZ.ComplexRightSector
public import GLZ.AiryContourError
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Angular and size estimates for a decaying exponential pair. -/

@[expose] public section

namespace GLZ

open Complex Set

theorem cos_ge_one_twenty_fifth_of_abs_le {θ : ℝ} (h : |θ| ≤ 153/100) :
    (1/25:ℝ) ≤ Real.cos θ := by
  have p : (153/100:ℝ) < Real.pi/2 := by linarith only [Real.pi_gt_d4]
  have e : (0:ℝ) < Real.pi/2-153/100 := sub_pos.mpr p
  have L := Real.sin_ge_sub_cube e.le
  have low : (405/10000:ℝ) ≤ Real.pi/2-153/100 := by linarith only [Real.pi_gt_d4]
  have hi : Real.pi/2-153/100 ≤ 41/1000 := by linarith only [Real.pi_lt_d4]
  have Q := pow_le_pow_left₀ e.le hi 3
  rw [Real.sin_pi_div_two_sub] at L
  rw [← Real.cos_abs]
  exact (show (1/25:ℝ) ≤ Real.cos (153/100) by linarith only [L,low,Q]).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_gt_d4]) h)

theorem re_ge_norm_of_abs_arg_le {z : ℂ} (h : |z.arg| ≤ 153/100) :
    (1/25)*‖z‖ ≤ z.re := by
  rw [← norm_mul_cos_arg]
  simpa only [mul_comm (1/25:ℝ)] using
    mul_le_mul_of_nonneg_left (cos_ge_one_twenty_fifth_of_abs_le h) (norm_nonneg z)

theorem InRightSector.mono {k l : ℝ} {z : ℂ} (h : InRightSector k z) (hle : k ≤ l) :
    InRightSector l z :=
  ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hle h.1)⟩

private theorem tan_abs_of_lt {x : ℝ} (hx : |x| < Real.pi/2) :
    Real.tan |x| = |Real.tan x| := by
  have hn := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (abs_nonneg x) hx.le
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h] at hn ⊢
    rw [abs_of_nonneg hn]
  · rw [abs_of_neg h,Real.tan_neg] at hn ⊢
    rw [abs_of_nonpos (neg_nonneg.mp hn)]

theorem InRightSector.of_abs_arg_le {z : ℂ} {θ : ℝ}
    (hz : |z.arg| ≤ θ) (hθ : θ < Real.pi/2) : InRightSector (Real.tan θ) z := by
  rcases eq_or_ne z 0 with rfl | hne
  · exact InRightSector.zero _
  have p : 0 < z.re := ((abs_arg_lt_pi_div_two_iff.mp (hz.trans_lt hθ)).resolve_right hne)
  refine ⟨p.le,(div_le_iff₀ p).mp ?_⟩
  rw [show |z.im|/z.re = |z.im/z.re| by rw [abs_div,abs_of_pos p],
    ← tan_arg,← tan_abs_of_lt (hz.trans_lt hθ)]
  exact Real.strictMonoOn_tan.monotoneOn
    (show |z.arg| ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith only [abs_nonneg z.arg,Real.pi_pos],hz.trans_lt hθ⟩)
    (show θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by have := abs_nonneg z.arg; linarith only [this,hz,Real.pi_pos],hθ⟩) hz

theorem InRightSector.abs_arg_le {z : ℂ} {θ : ℝ} (hz : InRightSector (Real.tan θ) z)
    (hθ : θ ∈ Ico (0:ℝ) (Real.pi/2)) : |z.arg| ≤ θ := by
  rcases eq_or_ne z 0 with rfl | hne
  · simpa only [arg_zero,abs_zero] using hθ.1
  have ne : z.re ≠ 0 := by
    intro h
    have i := hz.2
    rw [h,mul_zero,abs_nonpos_iff] at i
    exact hne (Complex.ext (by simpa only [zero_re] using h) (by simpa only [zero_im] using i))
  have p := lt_of_le_of_ne hz.1 (Ne.symm ne)
  have hp := abs_arg_lt_pi_div_two_iff.mpr (Or.inl p)
  apply Real.strictMonoOn_tan.le_iff_le (show |z.arg| ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith only [abs_nonneg z.arg,Real.pi_pos],hp⟩)
    (show θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [hθ.1,Real.pi_pos],hθ.2⟩) |>.mp
  rw [tan_abs_of_lt hp,tan_arg,abs_div,abs_of_pos p]
  exact (div_le_iff₀ p).mpr hz.2

theorem re_exp_mul_ge_norm {A z : ℂ} {θ : ℝ} (hz : InRightSector (Real.tan θ) z)
    (hθ : θ ∈ Ico (0:ℝ) (Real.pi/2)) (hB : θ+|A.im| ≤ 153/100) :
    (1/25)*‖Complex.exp A*z‖ ≤ (Complex.exp A*z).re := by
  rcases eq_or_ne z 0 with rfl | zn
  · simp
  have a := hz.abs_arg_le hθ
  have AN : A.im ∈ Ioc (-Real.pi) Real.pi := by
    have q := abs_le.mp (show |A.im| ≤ 153/100 by linarith only [hB,hθ.1])
    exact ⟨by linarith only [q.1,Real.pi_gt_d4],by linarith only [q.2,Real.pi_gt_d4]⟩
  have t : (Complex.exp A).arg = A.im := by
    rw [Complex.arg_exp,toIocMod_eq_self Real.two_pi_pos]
    simpa only [Real.two_pi_pos.ne', show -Real.pi+2*Real.pi = Real.pi by ring] using AN
  have V := (abs_add_le A.im z.arg).trans (show |A.im|+|z.arg| ≤ 153/100 by linarith only [hB,a])
  have H : (Complex.exp A*z).arg = A.im+z.arg := by
    apply (arg_mul (Complex.exp_ne_zero _) zn ?_).trans
      (congrArg (fun x : ℝ => x+z.arg) t)
    rw [t]
    exact ⟨by linarith only [(abs_le.mp V).1,Real.pi_gt_d4],by linarith only [(abs_le.mp V).2,Real.pi_gt_d4]⟩
  exact re_ge_norm_of_abs_arg_le (H.symm ▸ V)

theorem real_exp_one_sub_lower {x : ℝ} (hx : 0 < x) :
    x/(1+x) ≤ 1-Real.exp (-x) := by
  have H := Real.add_one_le_exp x
  have I := inv_anti₀ (show 0 < 1+x by positivity) (show 1+x ≤ Real.exp x by linarith only [H])
  rw [← Real.exp_neg] at I
  have a : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  linarith only [I,a]

theorem expPair_sector {k : ℝ} {X : ℂ} (hx : InRightSector k X) (hp : 0 < X.re) (hk : 0 ≤ k)
    {ε : ℂ} (he : ε = 1 ∨ ε = -1) :
    let M := 1+ε*Complex.exp (-X)
    1-Real.exp (-X.re) ≤ M.re ∧ InRightSector k M := by
  let M := 1+ε*Complex.exp (-X)
  let q := Real.exp (-X.re)
  have qp : 0 < q := Real.exp_pos _
  have lo : 1-q ≤ M.re := by
    have H := abs_re_le_norm (Complex.exp (-X))
    rw [norm_exp,neg_re] at H
    rcases he with e|e <;> simp only [M,e,one_mul,neg_one_mul,add_re,one_re,neg_re] <;> linarith only [(abs_le.mp H).1,(abs_le.mp H).2]
  have iM : |M.im| = q*|Real.sin X.im| := by
    rcases he with e|e <;>
      simp only [M,e,one_mul,neg_one_mul,add_im,one_im,zero_add,neg_im,exp_im,neg_re,Real.sin_neg,abs_neg,abs_mul,abs_of_pos qp,q]
  have ep : q*X.re ≤ 1-q := by
    have H := Real.add_one_le_exp X.re
    have E := mul_le_mul_of_nonneg_right (show 1+X.re ≤ Real.exp X.re by linarith only [H]) qp.le
    change (1+X.re)*q ≤ Real.exp X.re * Real.exp (-X.re) at E
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at E
    nlinarith only [E]
  refine ⟨lo, (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))).trans lo,?_⟩
  rw [iM]
  calc
    _ ≤ q*|X.im| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs qp.le
    _ ≤ k*(q*X.re) := (mul_le_mul_of_nonneg_left hx.2 qp.le).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (ep.trans lo) hk

theorem expPair_even_norm_lower {θ : ℝ} {X : ℂ} (hθ : θ ∈ Icc (0:ℝ) (153/100))
    (hx : InRightSector (Real.tan θ) X) (hp : 0 < X.re) : (1/100:ℝ) ≤ ‖1+Complex.exp (-X)‖ := by
  have hθ' : θ < Real.pi/2 := by linarith only [hθ.2,Real.pi_gt_d4]
  have c := cos_ge_one_twenty_fifth_of_abs_le (show |θ| ≤ 153/100 by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  have tanb : Real.tan θ ≤ 25 := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_iff₀ (show 0 < Real.cos θ by linarith only [c])).mpr
    linarith only [c,Real.sin_le_one θ]
  have ep := expPair_sector hx hp (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 hθ'.le)
    (ε := 1) (Or.inl rfl)
  simp only [one_mul] at ep
  apply le_trans _ (re_le_norm _)
  rcases le_or_gt (1/50:ℝ) X.re with p|p
  · apply le_trans _ ep.1
    apply le_trans _ (real_exp_one_sub_lower hp)
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [p])
  · have hi := (hx.mono tanb).2
    have y : |X.im| ≤ 1/2 := by linarith only [hi,p]
    have cy : 0 ≤ Real.cos (-X.im) := by
      apply Real.cos_nonneg_of_mem_Icc
      change -(Real.pi/2) ≤ -X.im ∧ -X.im ≤ Real.pi/2
      rw [← abs_le,abs_neg]
      exact y.trans (by linarith only [Real.pi_gt_three])
    simp only [add_re,one_re,exp_re,neg_re,neg_im]
    have := mul_nonneg (Real.exp_pos (-X.re)).le cy
    linarith only [this]

end GLZ
