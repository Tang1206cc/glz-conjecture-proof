module

public import GLZ.ReflectionPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! The first positive-axis contour has constant imaginary part and
strictly positive real part, with the latter bounded below at the saddle. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set

noncomputable def sinhCardinal (v : ℝ) : ℝ :=
  if v = 0 then 1 else Real.sinh v/v

private theorem sinhCardinal_even (v : ℝ) : sinhCardinal (-v) = sinhCardinal v := by
  by_cases h : v = 0 <;> simp [sinhCardinal,h]

private theorem sinhCardinal_mul (v : ℝ) : sinhCardinal v*v = Real.sinh v := by
  by_cases h : v = 0
  · simp [sinhCardinal,h]
  · simp only [sinhCardinal,h,↓reduceIte,div_mul_cancel₀ _ h]

theorem sinhCardinal_bounds (v : ℝ) :
    1 ≤ sinhCardinal v ∧ sinhCardinal v ≤ Real.cosh v := by
  have H (t : ℝ) (ht : 0 < t) : 1 ≤ sinhCardinal t ∧ sinhCardinal t ≤ Real.cosh t := by
    have D (s : ℝ) : HasDerivAt (fun y => y*Real.cosh y-Real.sinh y) (s*Real.sinh s) s := by
      have h := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
      change HasDerivAt (fun y => y*Real.cosh y-Real.sinh y) _ s at h
      convert h using 1
      simp only [id_eq,one_mul]
      ring
    have M : MonotoneOn (fun y => y*Real.cosh y-Real.sinh y) (Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun s _ => (D s).continuousAt.continuousWithinAt)
        (fun s _ => (D s).hasDerivWithinAt)
      intro s hs
      have h : 0 ≤ s := interior_subset hs
      exact mul_nonneg h (Real.sinh_nonneg_iff.mpr h)
    have S := M (show (0:ℝ) ∈ Ici 0 from le_rfl) ht.le ht.le
    simp only [zero_mul,Real.sinh_zero,sub_self] at S
    rw [sinhCardinal,ite_eq_right ht.ne',one_le_div ht,div_le_iff₀ ht]
    exact ⟨Real.self_le_sinh_iff.mpr ht.le,by linarith⟩
  rcases lt_trichotomy v 0 with hn | h | hp
  · simpa only [sinhCardinal_even,Real.cosh_neg] using H (-v) (neg_pos.mpr hn)
  · simp [h,sinhCardinal]
  · exact H v hp

noncomputable def contourAngle (ν v : ℝ) : ℝ :=
  Real.arccos (ν/sinhCardinal v)

theorem contourAngle_bounds {ν v : ℝ} (hp : 0 < ν) (_hν : ν < 1) :
    Real.arccos ν ≤ contourAngle ν v ∧ contourAngle ν v < Real.pi/2 := by
  have S := sinhCardinal_bounds v
  have Sp : 0 < sinhCardinal v := zero_lt_one.trans_le S.1
  refine ⟨Real.arccos_le_arccos ?_,Real.arccos_lt_pi_div_two.mpr (div_pos hp Sp)⟩
  apply (div_le_iff₀ Sp).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left S.1 hp.le

theorem contourAngle_cos {ν v : ℝ} (hp : 0 < ν) (hν : ν < 1) :
    Real.cos (contourAngle ν v) = ν/sinhCardinal v := by
  have h := (sinhCardinal_bounds v).1
  have p : 0 < ν/sinhCardinal v := div_pos hp (zero_lt_one.trans_le h)
  have q : ν/sinhCardinal v ≤ 1 := (div_le_one (zero_lt_one.trans_le h)).mpr (hν.le.trans h)
  exact Real.cos_arccos (by linarith) q

theorem reflectionPhase_parts (A B b v δ : ℝ) :
    let C := complexReflectionPhase A B b ((v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I)
    let ν := reflectionNu A B b
    C.re = 2*Real.cosh v*Real.sin δ-2*ν*δ ∧
      C.im = reflectionClock A B b+2*ν*v-2*Real.sinh v*Real.cos δ := by
  simp only
  rw [complexReflectionPhase_shift,Complex.sinh_add,Complex.sinh_mul_I,Complex.cosh_mul_I,
    ← Complex.ofReal_sinh,← Complex.ofReal_cosh,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,sub_re,sub_im,add_re,add_im,
    zero_mul,mul_zero,mul_one,one_mul,sub_zero,add_zero,zero_add]
  constructor <;> norm_num <;> ring

noncomputable def contourPoint (ν v : ℝ) : ℂ :=
  (v:ℂ)+(contourAngle ν v:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I

/-- This inequality holds on the entire vertical segment between the
straight shift through the saddle and the constant-imaginary contour. -/
theorem reflectionPhase_real_ge_saddle_mul_cosh {A B b v δ : ℝ}
    (hp : 0 < reflectionNu A B b) (hq : reflectionNu A B b < 1)
    (hd : δ ∈ Icc (Real.arccos (reflectionNu A B b)) (contourAngle (reflectionNu A B b) v)) :
    realPart (Real.arccos (reflectionNu A B b))*Real.cosh v ≤
      (complexReflectionPhase A B b ((v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I)).re := by
  let ν := reflectionNu A B b
  let β := Real.arccos ν
  let θ := contourAngle ν v
  have S := sinhCardinal_bounds v
  have Sp : 0 < sinhCardinal v := zero_lt_one.trans_le S.1
  have hb : β ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨Real.arccos_pos.mpr hq,Real.arccos_lt_pi_div_two.mpr hp⟩
  have th := contourAngle_bounds (v := v) hp hq
  let F (u : ℝ) := 2*Real.cosh v*Real.sin u-2*ν*u
  have D (u : ℝ) : HasDerivAt F (2*Real.cosh v*Real.cos u-2*ν) u := by
    have t := ((Real.hasDerivAt_sin u).const_mul (2*Real.cosh v)).sub
      ((hasDerivAt_id u).const_mul (2*ν))
    change HasDerivAt F _ u at t
    simpa only [id_eq,mul_one] using t
  have M : MonotoneOn F (Icc β θ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun u _ => (D u).continuousAt.continuousWithinAt)
      (fun u _ => (D u).hasDerivWithinAt)
    intro u hu
    have U : u ∈ Icc β θ := interior_subset hu
    have uI : u ∈ Icc (0:ℝ) Real.pi := ⟨hb.1.le.trans U.1,by
      have a : u ≤ θ := U.2
      have b : θ < Real.pi/2 := th.2
      linarith [Real.pi_pos]⟩
    have tI : θ ∈ Icc (0:ℝ) Real.pi := ⟨hb.1.le.trans th.1,by linarith [th.2,Real.pi_pos]⟩
    have c := Real.strictAntiOn_cos.antitoneOn uI tI U.2
    rw [show Real.cos θ = ν/sinhCardinal v from contourAngle_cos hp hq] at c
    have P : ν ≤ Real.cosh v*Real.cos u := calc
      _ = sinhCardinal v*(ν/sinhCardinal v) := by field_simp
      _ ≤ Real.cosh v*(ν/sinhCardinal v) := mul_le_mul_of_nonneg_right S.2 (div_nonneg hp.le Sp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_left c (zero_le_one.trans (Real.one_le_cosh v))
    linarith
  have b0 : realPart β*Real.cosh v ≤ F β := by
    unfold realPart F
    rw [show Real.cos β = ν from Real.cos_arccos (by linarith) hq.le]
    nlinarith only [mul_nonneg (mul_nonneg hp.le hb.1.le) (sub_nonneg.mpr (Real.one_le_cosh v))]
  rw [(reflectionPhase_parts A B b v δ).1]
  exact b0.trans (M ⟨le_rfl,th.1⟩ hd hd.1)

theorem reflectionPhase_real_ge_saddle {A B b v δ : ℝ}
    (hp : 0 < reflectionNu A B b) (hq : reflectionNu A B b < 1)
    (hd : δ ∈ Icc (Real.arccos (reflectionNu A B b)) (contourAngle (reflectionNu A B b) v)) :
    realPart (Real.arccos (reflectionNu A B b)) ≤
      (complexReflectionPhase A B b ((v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I)).re := by
  have hb : Real.arccos (reflectionNu A B b) ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨Real.arccos_pos.mpr hq,Real.arccos_lt_pi_div_two.mpr hp⟩
  exact (le_mul_of_one_le_right (realPart_pos hb).le (Real.one_le_cosh v)).trans
    (reflectionPhase_real_ge_saddle_mul_cosh hp hq hd)

/-- In an exterior neighborhood the same exponential damping holds
along the entire vertical segment from the real line to the graph. -/
theorem reflectionPhase_real_ge_exterior {A B b v δ : ℝ}
    (hp : 0 < reflectionNu A B b) (hq : reflectionNu A B b < 1/4)
    (hd : δ ∈ Icc (Real.arccos (reflectionNu A B b)) (Real.pi/2)) :
    (1/2:ℝ)*Real.cosh v ≤
      (complexReflectionPhase A B b ((v:ℂ)+(δ:ℂ)*I-((Real.pi/2:ℝ):ℂ)*I)).re := by
  let ν := reflectionNu A B b
  let β := Real.arccos ν
  have hb : β ∈ Ioo (0:ℝ) (Real.pi/2) :=
    ⟨Real.arccos_pos.mpr (by linarith),Real.arccos_lt_pi_div_two.mpr hp⟩
  have S : 3/4 ≤ Real.sin β := by
    have sb := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
    have cb : Real.cos β = ν := Real.cos_arccos (by linarith) (by linarith)
    have t := pow_lt_pow_left₀ hq hp.le (by decide : (2:ℕ) ≠ 0)
    by_contra! hs
    have e := pow_lt_pow_left₀ hs sb.le (by decide : (2:ℕ) ≠ 0)
    have U := Real.sin_sq_add_cos_sq β
    rw [cb] at U
    linarith
  have sd : 3/4 ≤ Real.sin δ := S.trans <|
    Real.monotoneOn_sin ⟨by linarith [hb.1,Real.pi_pos],hb.2.le⟩
      ⟨(show -(Real.pi/2) ≤ β by linarith [hb.1,Real.pi_pos]).trans hd.1,hd.2⟩ hd.1
  have L : 2*ν*δ ≤ 1 := calc
    _ ≤ 2*ν*(Real.pi/2) := mul_le_mul_of_nonneg_left hd.2 (by dsimp [ν]; positivity)
    _ = ν*Real.pi := by ring
    _ ≤ (1/4)*4 := mul_le_mul hq.le Real.pi_lt_four.le Real.pi_pos.le (by norm_num)
    _ = _ := by norm_num
  rw [(reflectionPhase_parts A B b v δ).1]
  change 1/2*Real.cosh v ≤ 2*Real.cosh v*Real.sin δ-2*ν*δ
  nlinarith only [L,mul_le_mul_of_nonneg_left sd (zero_le_one.trans (Real.one_le_cosh v)),Real.one_le_cosh v]

theorem reflectionPhase_contour {A B b v : ℝ} (hp : 0 < reflectionNu A B b) (hq : reflectionNu A B b < 1) :
    let ν := reflectionNu A B b
    let C := complexReflectionPhase A B b (contourPoint ν v)
    realPart (Real.arccos ν) ≤ C.re ∧ C.im = reflectionClock A B b := by
  dsimp only
  have h := contourAngle_bounds (v := v) hp hq
  constructor
  · exact reflectionPhase_real_ge_saddle hp hq ⟨h.1,le_rfl⟩
  · unfold contourPoint
    rw [(reflectionPhase_parts A B b v _).2,contourAngle_cos hp hq,← sinhCardinal_mul v]
    have S : 0 < sinhCardinal v := zero_lt_one.trans_le (sinhCardinal_bounds v).1
    field_simp [S.ne']
    ring

end GLZ.PositivePhase
