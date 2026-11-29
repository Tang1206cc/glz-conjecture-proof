module

public import GLZ.BetaTimeMonotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The real stationary branches in the sine coordinate. The exact
exponential form avoids logarithms in the rational vertex certificates. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set

noncomputable def realBetaLeft (g t : ℝ) : ℝ := Real.sin (betaTimeLeft g t)

noncomputable def realBetaRight (g t : ℝ) : ℝ := Real.sin (betaTimeRight g t)

private theorem stationary_mem (g : ℝ) : betaStationary g ∈ Ioo (-1:ℝ) 1 :=
  abs_lt.mp (betaStationary_abs_lt_one g)

private theorem arcsin_mem {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) :
    Real.arcsin z ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have a := Real.arcsin_lt_pi_div_two.mpr (show -z < 1 by linarith only [h.1])
  rw [Real.arcsin_neg] at a
  exact ⟨by linarith only [a],Real.arcsin_lt_pi_div_two.mpr h.2⟩

private theorem realBetaTime_arcsin {g z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) :
    realBetaTime g z = angularTime g (Real.arcsin z) := by
  rw [← realBetaTime_eq_angular,Real.sin_arcsin h.1.le h.2.le]

theorem realBetaTime_antiOn_left {g : ℝ} (hg : |g| ≤ 1) :
    StrictAntiOn (realBetaTime g) (Ioc (-1:ℝ) (betaStationary g)) := by
  intro x hx y hy h
  have f {z : ℝ} (hz : z ∈ Ioc (-1:ℝ) (betaStationary g)) :
      z ∈ Ioo (-1:ℝ) 1 := ⟨hz.1,hz.2.trans_lt (stationary_mem g).2⟩
  rw [realBetaTime_arcsin (f hx),realBetaTime_arcsin (f hy)]
  exact angularTime_antiOn_left hg
    ⟨(arcsin_mem (f hx)).1,Real.monotone_arcsin hx.2⟩
    ⟨(arcsin_mem (f hy)).1,Real.monotone_arcsin hy.2⟩
    (Real.arcsin_lt_arcsin hx.1.le h (f hy).2.le)

theorem realBetaTime_monoOn_right {g : ℝ} (hg : |g| ≤ 1) :
    StrictMonoOn (realBetaTime g) (Ico (betaStationary g) 1) := by
  intro x hx y hy h
  have f {z : ℝ} (hz : z ∈ Ico (betaStationary g) 1) :
      z ∈ Ioo (-1:ℝ) 1 := ⟨(stationary_mem g).1.trans_le hz.1,hz.2⟩
  rw [realBetaTime_arcsin (f hx),realBetaTime_arcsin (f hy)]
  exact angularTime_monoOn_right hg
    ⟨Real.monotone_arcsin hx.1,(arcsin_mem (f hx)).2⟩
    ⟨Real.monotone_arcsin hy.1,(arcsin_mem (f hy)).2⟩
    (Real.arcsin_lt_arcsin (f hx).1.le h hy.2.le)

private theorem left_angle_bounds {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    betaTimeLeft g t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have h := (betaTimeLeft_spec hg ht).1
  exact ⟨h.1,h.2.trans (stationaryAngle_spec g).1.2⟩

private theorem right_angle_bounds {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    betaTimeRight g t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
  have h := (betaTimeRight_spec hg ht).1
  exact ⟨(stationaryAngle_spec g).1.1.trans h.1,h.2⟩

private theorem sin_stationary (g : ℝ) : Real.sin (stationaryAngle g) = betaStationary g :=
  Real.sin_arcsin (stationary_mem g).1.le (stationary_mem g).2.le

theorem realBetaLeft_spec {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    realBetaLeft g t ∈ Ioo (-1:ℝ) (betaStationary g) ∧ realBetaTime g (realBetaLeft g t) = t := by
  have hx := left_angle_bounds hg ht
  obtain ⟨h,e⟩ := betaTimeLeft_spec hg ht
  have B : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have U := Real.strictMonoOn_sin (left_mem_Icc.mpr B) (Ioo_subset_Icc_self hx) h.1
  have V := Real.strictMonoOn_sin (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self (stationaryAngle_spec g).1) h.2
  rw [Real.sin_neg,Real.sin_pi_div_two] at U
  rw [sin_stationary] at V
  exact ⟨⟨U,V⟩,(realBetaTime_eq_angular _ _).trans e⟩

theorem realBetaRight_spec {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    realBetaRight g t ∈ Ioo (betaStationary g) 1 ∧ realBetaTime g (realBetaRight g t) = t := by
  have hx := right_angle_bounds hg ht
  obtain ⟨h,e⟩ := betaTimeRight_spec hg ht
  have B : -(Real.pi/2) ≤ Real.pi/2 := by linarith [Real.pi_pos]
  have U := Real.strictMonoOn_sin (Ioo_subset_Icc_self (stationaryAngle_spec g).1) (Ioo_subset_Icc_self hx) h.1
  have V := Real.strictMonoOn_sin (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr B) h.2
  rw [sin_stationary] at U
  rw [Real.sin_pi_div_two] at V
  exact ⟨⟨U,V⟩,(realBetaTime_eq_angular _ _).trans e⟩

theorem realBetaLeft_cell {g₀ g₁ g t₀ t₁ t : ℝ} (p : 0 ≤ g₀) (G : g ∈ Icc g₀ g₁)
    (h : |g₁| ≤ 1) (q : 0 < t₀) (T : t ∈ Icc t₀ t₁) :
    realBetaLeft g t ∈ Icc (realBetaLeft g₀ t₁) (realBetaLeft g₁ t₀) := by
  have G₀ : |g₀| ≤ 1 := by rw [abs_of_nonneg p]; linarith only [G.1,G.2,(abs_le.mp h).2]
  have G' : |g| ≤ 1 := by rw [abs_of_nonneg (p.trans G.1)]; linarith only [G.2,(abs_le.mp h).2]
  have t' : 0 < t := q.trans_le T.1
  have t₁' : 0 < t₁ := t'.trans_le T.2
  have l := (betaTimeLeft_time_antitone G₀ t' t₁' T.2).trans (betaTimeLeft_parameter_mono p G.1 G' t')
  have u := (betaTimeLeft_parameter_mono (p.trans G.1) G.2 h t').trans
    (betaTimeLeft_time_antitone h q t' T.1)
  exact ⟨Real.monotoneOn_sin (Ioo_subset_Icc_self (left_angle_bounds G₀ t₁'))
    (Ioo_subset_Icc_self (left_angle_bounds G' t')) l,
    Real.monotoneOn_sin (Ioo_subset_Icc_self (left_angle_bounds G' t'))
      (Ioo_subset_Icc_self (left_angle_bounds h q)) u⟩

theorem realBetaRight_cell {g₀ g₁ g t₀ t₁ t : ℝ} (p : 0 ≤ g₀) (G : g ∈ Icc g₀ g₁)
    (h : |g₁| ≤ 1) (q : 0 < t₀) (T : t ∈ Icc t₀ t₁) :
    realBetaRight g t ∈ Icc (realBetaRight g₀ t₀) (realBetaRight g₁ t₁) := by
  have G₀ : |g₀| ≤ 1 := by rw [abs_of_nonneg p]; linarith only [G.1,G.2,(abs_le.mp h).2]
  have G' : |g| ≤ 1 := by rw [abs_of_nonneg (p.trans G.1)]; linarith only [G.2,(abs_le.mp h).2]
  have t' : 0 < t := q.trans_le T.1
  have t₁' : 0 < t₁ := t'.trans_le T.2
  have l := (betaTimeRight_time_monotone G₀ q t' T.1).trans (betaTimeRight_parameter_mono p G.1 G' t')
  have u := (betaTimeRight_parameter_mono (p.trans G.1) G.2 h t').trans
    (betaTimeRight_time_monotone h t' t₁' T.2)
  exact ⟨Real.monotoneOn_sin (Ioo_subset_Icc_self (right_angle_bounds G₀ q))
    (Ioo_subset_Icc_self (right_angle_bounds G' t')) l,
    Real.monotoneOn_sin (Ioo_subset_Icc_self (right_angle_bounds G' t'))
      (Ioo_subset_Icc_self (right_angle_bounds h t₁')) u⟩

theorem realBetaTime_exp {g z : ℝ} (hz : z^2 < 1) :
    Real.exp (-realBetaTime g z) =
      Real.exp (g*(z-betaStationary g))*(1-z^2)/(1-(betaStationary g)^2) := by
  let s := betaStationary g
  obtain ⟨P,_,M⟩ := betaStationary_spec g
  change betaPeak g = g*s+Real.log (1-s^2) at M
  unfold realBetaTime
  rw [M,show -(g*s+Real.log (1-s^2)-g*z-Real.log (1-z^2)) =
    g*(z-s)+(Real.log (1-z^2)-Real.log (1-s^2)) by ring]
  rw [Real.exp_add,Real.exp_sub,Real.exp_log (sub_pos.mpr hz),Real.exp_log P]
  ring

theorem realBetaLeft_vertex {g t a b : ℝ} (hg : |g| ≤ 1) (ht : 0 < t)
    (ha : a ∈ Ioc (-1:ℝ) (betaStationary g)) (hb : b ∈ Ioc (-1:ℝ) (betaStationary g))
    (l : t ≤ realBetaTime g a) (u : realBetaTime g b ≤ t) :
    realBetaLeft g t ∈ Icc a b := by
  obtain ⟨z,hz⟩ := realBetaLeft_spec hg ht
  have Z : realBetaLeft g t ∈ Ioc (-1:ℝ) (betaStationary g) := Ioo_subset_Ioc_self z
  refine ⟨?_,?_⟩
  · by_contra! H
    have m := realBetaTime_antiOn_left hg Z ha H
    linarith only [m,l,hz]
  · by_contra! H
    have m := realBetaTime_antiOn_left hg hb Z H
    linarith only [m,u,hz]

theorem realBetaRight_vertex {g t a b : ℝ} (hg : |g| ≤ 1) (ht : 0 < t)
    (ha : a ∈ Ico (betaStationary g) 1) (hb : b ∈ Ico (betaStationary g) 1)
    (l : realBetaTime g a ≤ t) (u : t ≤ realBetaTime g b) :
    realBetaRight g t ∈ Icc a b := by
  obtain ⟨z,hz⟩ := realBetaRight_spec hg ht
  have Z : realBetaRight g t ∈ Ico (betaStationary g) 1 := Ioo_subset_Ico_self z
  refine ⟨?_,?_⟩
  · by_contra! H
    have m := realBetaTime_monoOn_right hg Z ha H
    linarith only [m,l,hz]
  · by_contra! H
    have m := realBetaTime_monoOn_right hg hb Z H
    linarith only [m,u,hz]

end GLZ.WaveNodes
