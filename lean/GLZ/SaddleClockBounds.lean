module

public import GLZ.SaddleActionBounds
public import GLZ.AiryPhaseGap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The saddle phase has the correct alternating sign at the prescribed
probes. The reflected phase is separated where a common rotation is not used. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

theorem saddleProbe_deficit {N j : ℕ} (hj : 5 ≤ j) :
    (21/4)*Real.pi/(((N:ℝ)+1)-1/2) ≤ Real.pi/2-saddleTarget N j := by
  have E : 2*((N/2:ℕ):ℝ)+(N%2:ℕ) = (N:ℝ) := by exact_mod_cast (show 2*(N/2)+N%2=N by omega)
  have J : (5:ℝ) ≤ j := by exact_mod_cast hj
  have D : 0 < (N:ℝ)+1/2 := by positivity
  rw [show (((N:ℝ)+1)-1/2) = (N:ℝ)+1/2 by ring]
  apply (div_le_iff₀ D).mpr
  rw [saddleTarget,sub_mul,div_mul_cancel₀ _ D.ne']
  rw [show Real.pi/2*((N:ℝ)+1/2)-Real.pi*(((N/2:ℕ):ℝ)-(j:ℝ)+(N%2:ℕ)/2) =
    Real.pi*((j:ℝ)+1/4) by linear_combination -(Real.pi/2)*E,mul_comm (21/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [J]) Real.pi_pos.le

theorem saddleProbe_carrier {N j : ℕ} (hj : j ≤ N/2) :
    I^(N+1)*Complex.exp (-((((N:ℝ)+1/2)*saddleTarget N j:ℝ):ℂ)*I) = (-1:ℂ)^j*I := by
  let k := N-2*j
  have E : 2*((N/2:ℕ):ℝ)+(N%2:ℕ) = (N:ℝ) := by exact_mod_cast (show 2*(N/2)+N%2=N by omega)
  have K : (k:ℝ) = (N:ℝ)-2*(j:ℝ) := by
    unfold k
    rw [Nat.cast_sub (show 2*j ≤ N by omega),Nat.cast_mul,Nat.cast_ofNat]
  have D : 0 < (N:ℝ)+1/2 := by positivity
  have F : ((N:ℝ)+1/2)*saddleTarget N j = (k:ℝ)*(Real.pi/2) := by
    have x : ((N/2:ℕ):ℝ)-(j:ℝ)+(N%2:ℕ)/2 = (k:ℝ)/2 := by linarith only [E,K]
    rw [saddleTarget,x]
    field_simp [D.ne'] <;> ring
  have n : Complex.exp (((-Real.pi/2:ℝ):ℂ)*I) = -I := by
    rw [Complex.exp_mul_I,← ofReal_cos,← ofReal_sin]
    simp only [neg_div,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,
      ofReal_zero,ofReal_neg,ofReal_one,zero_add,neg_one_mul]
  rw [F,show -(((k:ℝ)*(Real.pi/2):ℝ):ℂ)*I = (k:ℂ)*(((-Real.pi/2:ℝ):ℂ)*I) by push_cast; ring,
    Complex.exp_nat_mul,n,show N+1 = k+(2*j+1) by dsimp [k]; omega,pow_add,pow_add,pow_mul,pow_one]
  have i : I*(-I) = 1 := by rw [mul_neg,← pow_two,I_sq,neg_neg]
  rw [show I^k*((I^2)^j*I)*(-I)^k = (I^k*(-I)^k)*((I^2)^j*I) by ring,
    ← mul_pow,i,one_pow,one_mul,I_sq]

private theorem cos_saddle_mem {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) :
    Real.cos β ∈ Ioo (0:ℝ) 1 := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ.1,Real.pi_pos],hβ.2⟩,?_⟩
  have a := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show β ∈ Icc 0 Real.pi from ⟨hβ.1.le,by linarith only [hβ.2,Real.pi_pos]⟩) hβ.1
  simpa only [Real.cos_zero] using a

theorem saddleClock_lambda_lower {N j : ℕ} (hN : 400 ≤ N) (hj : 5 ≤ j)
    {T s β : ℝ} (hT : 0 ≤ T) (TU : T ≤ 614/1000) (hs : s ∈ Icc (0:ℝ) 1)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hphase : phase T s β = saddleTarget N j) :
    23 ≤ saddleLambda (width T s (Real.cos β)) ((N:ℝ)+1) β := by
  let ν := Real.cos β
  let W := width T s ν
  have hp := cos_saddle_mem hβ
  have W₀ : 0 ≤ W := by
    unfold W width
    have h := Real.log_nonpos hp.1.le hp.2.le
    exact mul_nonneg hp.1.le (sub_nonneg_of_le (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs.1 h,hT]))
  have m : (400:ℝ) ≤ (N:ℝ)+1 := by
    have h : (400:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [h]
  rcases le_or_gt β (1/2) with h | h
  · apply saddleLambda_ge_twentyThree m W₀ hβ h
    change _ ≤ Real.pi/2-phase T s β
    rw [hphase]
    exact saddleProbe_deficit hj
  · have W₁ := (width_upper_bounds hT TU hs ⟨hp.1,hp.2.le⟩).2
    have C := Real.one_sub_sq_div_two_le_cos (x := β)
    have W₂ : W ≤ 614/1000+β^2 := by linarith only [W₁,C]
    exact (by norm_num : (23:ℝ) ≤ 40).trans (saddleLambda_ge_forty m W₀ W₂ hβ h.le)

private theorem mul_neg_log_le_exp_inv {ν : ℝ} (hν : 0 < ν) : ν*(-Real.log ν) ≤ (Real.exp 1)⁻¹ := by
  have p : 0 < (Real.exp 1)⁻¹/ν := div_pos (inv_pos.mpr (Real.exp_pos _)) hν
  have e := Real.log_le_sub_one_of_pos p
  rw [Real.log_div (inv_ne_zero (Real.exp_ne_zero _)) hν.ne',Real.log_inv,Real.log_exp] at e
  have q := mul_le_mul_of_nonneg_left e hν.le
  have Q : ν*((Real.exp 1)⁻¹/ν-1) = (Real.exp 1)⁻¹-ν := by
    field_simp [hν.ne'] <;> ring
  rw [Q] at q
  linarith only [q]

theorem saddleCosine_gt_quarter_of_phase {T s β : ℝ} (hT : 0 ≤ T) (TU : T ≤ 614/1000)
    (hs : s ∈ Icc (0:ℝ) 1) (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (θ : Real.pi/4 ≤ phase T s β) :
    1/4 < Real.cos β := by
  by_contra! h
  let ν := Real.cos β
  let W := width T s ν
  let C := action T s β
  have v := cos_saddle_mem hβ
  have p := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith only [hβ.2,Real.pi_pos])
  have cv : (24/25:ℝ) ≤ Real.sin β := by
    apply (sq_le_sq₀ (by norm_num) p.le).mp
    have D := pow_le_pow_left₀ v.1.le h 2
    nlinarith only [D,Real.sin_sq_add_cos_sq β]
  have R : (11/10:ℝ) < realPart β := by
    have Q := mul_le_mul h hβ.2.le hβ.1.le (by norm_num : (0:ℝ) ≤ 1/4)
    unfold realPart
    nlinarith only [cv,Q,Real.pi_lt_d2]
  have log := mul_neg_log_le_exp_inv v.1
  have bound : (Real.exp 1)⁻¹ ≤ (2/5:ℝ) := by
    apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    exact (by norm_num : (2/5:ℝ)⁻¹ ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have WU : W < 1 := by
    have e := mul_le_mul h TU hT (by norm_num : (0:ℝ) ≤ 1/4)
    have P := mul_nonneg v.1.le (neg_nonneg.mpr (Real.log_nonpos v.1.le v.2.le))
    have q := (mul_le_of_le_one_left P hs.2).trans (log.trans bound)
    unfold W width
    nlinarith only [e,q]
  have c₀ : C.re = realPart β := by simp [C,action]
  have c₁ : C.im = W := by simp [C,action,W,ν]
  have H : C.arg < Real.pi/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (c₀.symm ▸ realPart_pos hβ))
  change Real.pi/4 ≤ C.arg at θ
  have E₁ := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi/4 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [Real.pi_pos]⟩)
    (show C.arg ∈ Icc 0 Real.pi from ⟨(show 0 ≤ Real.pi/4 by positivity).trans θ,Complex.arg_le_pi _⟩) θ
  have E₂ := Real.strictMonoOn_sin.monotoneOn
    (show Real.pi/4 ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩)
    (show C.arg ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith only [Real.pi_pos,θ],H.le⟩) θ
  rw [Real.cos_pi_div_four] at E₁
  rw [Real.sin_pi_div_four] at E₂
  have e := mul_le_mul_of_nonneg_left (E₁.trans E₂) (norm_nonneg C)
  rw [norm_mul_cos_arg,norm_mul_sin_arg,c₀,c₁] at e
  linarith only [e,R,WU]

theorem saddle_reflectedNorm_bounds {W β Δ t : ℝ} (W₀ : 0 < W) (WU : W ≤ 2)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hΔ : Real.pi/2 ≤ Δ) (ht : 0 ≤ t) :
    let C := saddleValue W β
    max (1+t) (11/10) ≤ ‖C*((1+t:ℝ):ℂ)+(Δ:ℂ)‖/‖C‖ := by
  let C := saddleValue W β
  let S := C*((1+t:ℝ):ℂ)+(Δ:ℂ)
  let L := ‖C‖
  have lp : 0 < L := saddleValue_norm_pos W hβ
  have r₀ := realPart_pos hβ
  have r₁ : realPart β ≤ 2 := by
    unfold realPart
    linarith only [Real.sin_le_one β,mul_pos hβ.1 (cos_saddle_mem hβ).1]
  have R : L^2 = (realPart β)^2+W^2 := by
    unfold L C
    rw [Complex.sq_norm,normSq_apply,← sq,← sq,saddleValue_re,saddleValue_im]
  have R₁ : L^2 ≤ 8 := by
    have a := pow_le_pow_left₀ r₀.le r₁ 2
    have b := pow_le_pow_left₀ W₀.le WU 2
    linarith only [R,a,b]
  have s : ‖S‖^2 = L^2*(1+t)^2+2*Δ*(realPart β)*(1+t)+Δ^2 := by
    unfold S
    rw [Complex.sq_norm,normSq_apply,← sq,← sq]
    simp only [add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,sub_zero,zero_add,
      add_zero,C,saddleValue_re,saddleValue_im]
    linear_combination -((1+t)^2)*R
  have p : 0 < Δ := Real.pi_div_two_pos.trans_le hΔ
  have q : 0 ≤ 2*Δ*realPart β*(1+t) := by positivity
  apply (le_div_iff₀ lp).mpr
  apply (sq_le_sq₀ (by positivity) (norm_nonneg S)).mp
  rcases le_total (1+t) (11/10:ℝ) with h | h
  · rw [max_eq_right h,mul_pow]
    have x : (9/4:ℝ) ≤ Δ^2 := by
      have z : (3/2:ℝ) ≤ Δ := by linarith only [hΔ,Real.pi_gt_d2]
      exact (by norm_num : (9/4:ℝ) ≤ (3/2)^2).trans (pow_le_pow_left₀ (by norm_num) z 2)
    have c : L^2 ≤ L^2*(1+t)^2 := le_mul_of_one_le_right (sq_nonneg L)
      (by nlinarith only [ht,sq_nonneg t])
    nlinarith only [s,R₁,c,x,q]
  · rw [max_eq_left h,mul_pow]
    nlinarith only [s,q,sq_nonneg Δ]

end GLZ.PositivePhase
