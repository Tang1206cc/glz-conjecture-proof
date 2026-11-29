module

public import GLZ.PositiveReflection
public import GLZ.PositiveRadii
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The clock in the double Gamma reflection agrees with the previously
defined saddle width and with the physical turning coordinate. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def spectralContrast (A B : ℝ) : ℝ :=
  (A-B)/(A+B)

noncomputable def turnWidth (s : ℝ) : ℝ :=
  2*s-(1+s)*Real.log (1+s)+(1-s)*Real.log (1-s)

private theorem turnWidth_derivative {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt turnWidth (-Real.log (1-s^2)) s := by
  have A : 0 < 1+s := by linarith [hs.1]
  have B : 0 < 1-s := sub_pos.mpr hs.2
  have d := hasDerivAt_id s
  have da : HasDerivAt (fun x : ℝ => 1+x) 1 s := d.const_add _
  have db : HasDerivAt (fun x : ℝ => 1-x) (-1) s := d.const_sub _
  have C := ((d.const_mul 2).sub (da.mul (da.log A.ne'))).add (db.mul (db.log B.ne'))
  change HasDerivAt turnWidth _ s at C
  convert C using 1
  change -Real.log (1-s^2) =
    2*1-(1*Real.log (1+s)+(1+s)*(1/(1+s)))+
      (-1*Real.log (1-s)+(1-s)*(-1/(1-s)))
  rw [show 1-s^2 = (1+s)*(1-s) by ring,Real.log_mul A.ne' B.ne']
  field_simp [A.ne',B.ne']
  ring

theorem turnIntegral_eq_turnWidth {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    turnIntegral s = turnWidth s := by
  have dom {x : ℝ} (hx : x ∈ Icc (0:ℝ) s) : x ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith [hx.1],hx.2.trans_lt hs.2⟩
  have pos {x : ℝ} (hx : x ∈ Icc (0:ℝ) s) : 0 < 1-x^2 := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring]
    exact mul_pos (by linarith [hx.1]) (sub_pos.mpr (dom hx).2)
  have f : ContinuousOn (fun x : ℝ => -Real.log (1-x^2)) (Icc (0:ℝ) s) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).log (fun _ hx => (pos hx).ne')).neg
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := turnWidth)
    (a := 0) (b := s)
    (fun x hx => turnWidth_derivative (dom (by simpa only [uIcc_of_le hs.1.le] using hx)))
    ((show ContinuousOn (fun x : ℝ => -Real.log (1-x^2)) (uIcc 0 s) by rwa [uIcc_of_le hs.1.le]).intervalIntegrable)
  change turnIntegral s = turnWidth s - turnWidth 0 at eq
  simpa [show turnWidth 0 = 0 by simp [turnWidth]] using eq

theorem turnIntegral_le_614 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    turnIntegral s ≤ 614/1000 := by
  have ct : Continuous turnWidth := by
    unfold turnWidth
    exact ((continuous_id.const_mul 2).sub
      (Real.continuous_mul_log.comp (continuous_const.add continuous_id))).add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have d {x : ℝ} (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt turnWidth (-Real.log (1-x^2)) x := by
    rw [interior_Icc] at hx
    exact turnWidth_derivative ⟨by linarith [hx.1],hx.2⟩
  have mono : MonotoneOn turnWidth (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) ct.continuousOn
      (fun _ hx => (d hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(d hx).deriv]
    rw [interior_Icc] at hx
    have h : x^2 < 1 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (2:ℕ) ≠ 0)
    exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr h.le) (by nlinarith [sq_nonneg x]))
  have le := mono ⟨hs.1.le,hs.2.le⟩ (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hs.2.le
  have end_value : turnWidth 1 = 2-2*Real.log 2 := by norm_num [turnWidth]
  rw [turnIntegral_eq_turnWidth hs]
  rw [end_value] at le
  linarith [Real.log_two_gt_d9]

theorem turnWidth_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < turnWidth s := by
  have S : StrictMonoOn turnWidth (Ico (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro t ht
      exact (turnWidth_derivative ⟨by linarith [ht.1],ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(turnWidth_derivative ⟨by linarith [ht.1],ht.2⟩).deriv,neg_pos]
      have h : t^2 < 1 := by
        simpa only [one_pow] using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (2:ℕ) ≠ 0)
      exact Real.log_neg (sub_pos.mpr h) (by linarith [sq_pos_of_pos ht.1])
  have Z : turnWidth 0 = 0 := by simp [turnWidth]
  rw [← Z]
  exact S (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) ⟨hs.1.le,hs.2⟩ hs.1

theorem reflectionClock_eq_width {A B b : ℝ} (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) :
    reflectionClock A B b =
      width (turnWidth (spectralContrast A B)) (spectralContrast A B) (reflectionNu A B b) := by
  let S := (A+B)/2
  let s := spectralContrast A B
  let ν := reflectionNu A B b
  have Sp : 0 < S := by dsimp [S]; positivity
  have A' : A = S*(1+s) := by
    dsimp [S,s,spectralContrast]
    field_simp [show A+B ≠ 0 by positivity]
    ring
  have B' : B = S*(1-s) := by
    dsimp [S,s,spectralContrast]
    field_simp [show A+B ≠ 0 by positivity]
    ring
  have sp : 0 < 1+s := by
    have h : S*(1+s) > 0 := A' ▸ hA
    exact pos_of_mul_pos_right h Sp.le
  have sm : 0 < 1-s := by
    have h : S*(1-s) > 0 := B' ▸ hB
    exact pos_of_mul_pos_right h Sp.le
  have nE : ν = b*S := by dsimp [ν,S,reflectionNu]; ring
  have ln : Real.log ν = Real.log b+Real.log S := by rw [nE,Real.log_mul hb.ne' Sp.ne']
  have la : Real.log A = Real.log S+Real.log (1+s) := by rw [A',Real.log_mul Sp.ne' sp.ne']
  have lb : Real.log B = Real.log S+Real.log (1-s) := by rw [B',Real.log_mul Sp.ne' sm.ne']
  unfold reflectionClock
  change _ = ν*(turnWidth s-2*s*Real.log ν)
  rw [la,lb,ln,nE,A',B']
  unfold turnWidth
  ring

theorem spectralContrast_mem {A B : ℝ} (hB : 0 < B) (hAB : B < A) :
    spectralContrast A B ∈ Ioo (0:ℝ) 1 := by
  have p : 0 < A+B := add_pos (hB.trans hAB) hB
  refine ⟨div_pos (sub_pos.mpr hAB) p,?_⟩
  unfold spectralContrast
  apply (div_lt_iff₀ p).mpr
  linarith

theorem reflectionClock_pos {A B b : ℝ} (hB : 0 < B) (hAB : B < A) (hb : 0 < b)
    (hn : reflectionNu A B b ≤ 1) : 0 < reflectionClock A B b := by
  have hA := hB.trans hAB
  have S := spectralContrast_mem hB hAB
  rw [reflectionClock_eq_width hA hB hb]
  apply width_pos (turnWidth_pos S) S.1.le
  exact ⟨by unfold reflectionNu; positivity,hn⟩

theorem reflectionNu_sq {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    let c := a/(a-1)^2
    reflectionNu (a-1) (1-a⁻¹) b ^ 2 = turn c/(c/b^2) := by
  dsimp only
  have A : a ≠ 0 := by linarith
  have B : a-1 ≠ 0 := sub_ne_zero.mpr ha.ne'
  unfold reflectionNu turn
  field_simp [A,B,hb.ne']
  ring

noncomputable def complexReflectionPhase (A B b : ℝ) (z : ℂ) : ℂ :=
  2*Complex.cosh z-((Real.pi*reflectionNu A B b:ℝ):ℂ)+
    I*((reflectionClock A B b:ℂ)+2*(reflectionNu A B b:ℂ)*z)

theorem complexReflectionPhase_ofReal (A B b u : ℝ) :
    complexReflectionPhase A B b (u:ℂ) = reflectionPhase A B b u := by
  unfold complexReflectionPhase reflectionPhase
  rw [← Complex.ofReal_cosh]
  push_cast
  ring

theorem complexReflectionPhase_shift (A B b : ℝ) (z : ℂ) :
    complexReflectionPhase A B b (z-((Real.pi/2:ℝ):ℂ)*I) =
      I*((reflectionClock A B b:ℂ)+2*(reflectionNu A B b:ℂ)*z-2*Complex.sinh z) := by
  unfold complexReflectionPhase
  rw [Complex.cosh_sub,Complex.cosh_mul_I,Complex.sinh_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp only [ofReal_zero,ofReal_one,mul_zero,one_mul,zero_sub,ofReal_mul,ofReal_div,ofReal_ofNat]
  apply Complex.ext <;> simp [mul_re,mul_im] <;> ring

end GLZ.PositivePhase
