module

public import GLZ.BetaGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Each positive real time has one preimage on either side of the
stationary point of the Beta profile. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Real

theorem angularTime_roots {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    (∃! x : ℝ, x ∈ Ioo (-(Real.pi/2)) (stationaryAngle g) ∧ angularTime g x = t) ∧
    (∃! x : ℝ, x ∈ Ioo (stationaryAngle g) (Real.pi/2) ∧ angularTime g x = t) := by
  let x₀ := stationaryAngle g
  obtain ⟨h₀,hZ,_⟩ := stationaryAngle_spec g
  have cp := Real.cos_pos_of_mem_Ioo h₀
  let δ := min (Real.cos x₀/2) (Real.exp (-(t+|g|+1)/2))
  have δp : 0 < δ := lt_min (half_pos cp) (Real.exp_pos _)
  have δc : δ < Real.cos x₀ := (min_le_left _ _).trans_lt (half_lt_self cp)
  have δ1 : δ < 1 := δc.trans_le (Real.cos_le_one _)
  let b := Real.arccos δ
  have bp : 0 < b := Real.arccos_pos.mpr δ1
  have bh : b < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr δp
  have cb : Real.cos b = δ := Real.cos_arccos (by linarith) δ1.le
  have ap : |x₀| < Real.pi/2 := abs_lt.mpr h₀
  have ab : |x₀| < b := by
    have ha : |x₀| ∈ Icc (0:ℝ) Real.pi := ⟨abs_nonneg _,by linarith [ap,Real.pi_pos]⟩
    have bb : b ∈ Icc (0:ℝ) Real.pi := ⟨bp.le,by linarith [bh,Real.pi_pos]⟩
    apply (Real.strictAntiOn_cos.lt_iff_gt bb ha).mp
    rw [cb,Real.cos_abs]
    exact δc
  have left : -b < x₀ := by have e := neg_le_abs x₀; linarith
  have right : x₀ < b := (le_abs_self _).trans_lt ab
  have ℓ : Real.log δ ≤ -(t+|g|+1)/2 := by
    have D := Real.log_le_log δp (show δ ≤ Real.exp (-(t+|g|+1)/2) from min_le_right _ _)
    simpa only [Real.log_exp] using D
  have pk : 0 ≤ betaPeak g := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,Real.log_one,mul_zero,zero_add] using
      (betaPeak_majorizes (g := g) (z := 0) (by norm_num))
  have upper {u : ℝ} (hu : Real.cos u = δ) : t < angularTime g u := by
    have B : g*Real.sin u ≤ |g| := calc
      _ ≤ |g*Real.sin u| := le_abs_self _
      _ = |g| * |Real.sin u| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    unfold angularTime
    rw [hu]
    linarith
  have c (a b : ℝ) (ha : -(Real.pi/2) < a) (hb : b < Real.pi/2) :
      ContinuousOn (angularTime g) (Icc a b) :=
    fun x hx => (angularTime_derivative g ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩).continuousAt.continuousWithinAt
  constructor
  · have hbL : -(Real.pi/2) < -b := neg_lt_neg bh
    have atLeft : t < angularTime g (-b) := upper (by rw [Real.cos_neg,cb])
    have H : -t ∈ Ioo (-angularTime g (-b)) (-angularTime g x₀) := by
      exact ⟨neg_lt_neg atLeft,neg_lt_neg (hZ.trans_lt ht)⟩
    obtain ⟨x,hx,e⟩ := intermediate_value_Ioo left.le (c (-b) x₀ hbL h₀.2).neg H
    have hxL : x ∈ Ioo (-(Real.pi/2)) x₀ := ⟨hbL.trans hx.1,hx.2⟩
    have ex : angularTime g x = t := neg_injective e
    exact ⟨x,⟨hxL,ex⟩,fun y hy =>
      (angularTime_antiOn_left hg).injOn ⟨hy.1.1,hy.1.2.le⟩ ⟨hxL.1,hxL.2.le⟩ (hy.2.trans ex.symm)⟩
  · have H : t ∈ Ioo (angularTime g x₀) (angularTime g b) := ⟨hZ.trans_lt ht,upper cb⟩
    obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo right.le (c x₀ b h₀.1 bh) H
    have hxR : x ∈ Ioo x₀ (Real.pi/2) := ⟨hx.1,hx.2.trans bh⟩
    exact ⟨x,⟨hxR,ex⟩,fun y hy =>
      (angularTime_monoOn_right hg).injOn ⟨hy.1.1.le,hy.1.2⟩ ⟨hxR.1.le,hxR.2⟩ (hy.2.trans ex.symm)⟩

end GLZ.WaveNodes
