module

public import GLZ.BetaTimeRoots
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The change of measure to real Beta time has a positive density whose
derivative is the sum of the inverse-branch derivatives. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter
open scoped Topology

noncomputable def betaTimeLeft (g t : ℝ) : ℝ :=
  Classical.epsilon fun x => x ∈ Ioo (-(Real.pi/2)) (stationaryAngle g) ∧ angularTime g x = t

noncomputable def betaTimeRight (g t : ℝ) : ℝ :=
  Classical.epsilon fun x => x ∈ Ioo (stationaryAngle g) (Real.pi/2) ∧ angularTime g x = t

theorem betaTimeLeft_spec {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    betaTimeLeft g t ∈ Ioo (-(Real.pi/2)) (stationaryAngle g) ∧
      angularTime g (betaTimeLeft g t) = t :=
  Classical.epsilon_spec (angularTime_roots hg ht).1.exists

theorem betaTimeRight_spec {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    betaTimeRight g t ∈ Ioo (stationaryAngle g) (Real.pi/2) ∧
      angularTime g (betaTimeRight g t) = t :=
  Classical.epsilon_spec (angularTime_roots hg ht).2.exists

private theorem left_full {g x : ℝ} (hx : x ∈ Ioo (-(Real.pi/2)) (stationaryAngle g)) :
    x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
  ⟨hx.1,hx.2.trans (stationaryAngle_spec g).1.2⟩

private theorem right_full {g x : ℝ} (hx : x ∈ Ioo (stationaryAngle g) (Real.pi/2)) :
    x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
  ⟨(stationaryAngle_spec g).1.1.trans hx.1,hx.2⟩

private theorem left_slope_neg {g x : ℝ} (hg : |g| ≤ 1)
    (hx : x ∈ Ioo (-(Real.pi/2)) (stationaryAngle g)) : angularSlope g x < 0 := by
  rw [← (stationaryAngle_spec g).2.2]
  exact angularSlope_strictMono hg (left_full hx) (stationaryAngle_spec g).1 hx.2

private theorem right_slope_pos {g x : ℝ} (hg : |g| ≤ 1)
    (hx : x ∈ Ioo (stationaryAngle g) (Real.pi/2)) : 0 < angularSlope g x := by
  rw [← (stationaryAngle_spec g).2.2]
  exact angularSlope_strictMono hg (stationaryAngle_spec g).1 (right_full hx) hx.1

private theorem left_time_pos {g x : ℝ} (hg : |g| ≤ 1)
    (hx : x ∈ Ioo (-(Real.pi/2)) (stationaryAngle g)) : 0 < angularTime g x := by
  rw [← (stationaryAngle_spec g).2.1]
  exact angularTime_antiOn_left hg ⟨hx.1,hx.2.le⟩ ⟨(stationaryAngle_spec g).1.1,le_rfl⟩ hx.2

private theorem right_time_pos {g x : ℝ} (hg : |g| ≤ 1)
    (hx : x ∈ Ioo (stationaryAngle g) (Real.pi/2)) : 0 < angularTime g x := by
  rw [← (stationaryAngle_spec g).2.1]
  exact angularTime_monoOn_right hg ⟨le_rfl,(stationaryAngle_spec g).1.2⟩ ⟨hx.1.le,hx.2⟩ hx.1

private theorem angularTime_strictDeriv (g : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    HasStrictDerivAt (angularTime g) (angularSlope g x) x := by
  have p := (Real.cos_pos_of_mem_Ioo hx).ne'
  have h := (((Real.hasStrictDerivAt_sin x).const_mul g).const_sub (betaPeak g)).sub
    (((Real.hasStrictDerivAt_cos x).log p).const_mul 2)
  change HasStrictDerivAt (angularTime g) _ x at h
  convert h using 1
  unfold angularSlope
  rw [Real.tan_eq_sin_div_cos]
  ring

private theorem branch_inverse_derivative {g t : ℝ} (ht : 0 < t) {J : Set ℝ} (hJ : IsOpen J)
    (sub : J ⊆ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hp : ∀ x ∈ J, 0 < angularTime g x) (hn : ∀ x ∈ J, angularSlope g x ≠ 0)
    (inj : InjOn (angularTime g) J) {inv : ℝ → ℝ}
    (spec : ∀ v > 0, inv v ∈ J ∧ angularTime g (inv v) = v) :
    HasDerivAt inv (angularSlope g (inv t))⁻¹ t := by
  have hx := (spec t ht).1
  have E := (spec t ht).2
  have d := angularTime_strictDeriv g (sub hx)
  have ne := hn (inv t) hx
  have w := d.hasStrictFDerivAt_equiv ne
  have L : ∀ᶠ x in 𝓝 (inv t), inv (angularTime g x) = x := by
    filter_upwards [hJ.mem_nhds hx] with x hx
    have s := spec (angularTime g x) (hp x hx)
    exact inj s.1 hx s.2
  have C : ContinuousAt inv (angularTime g (inv t)) := by
    apply w.localInverse_continuousAt.congr
    filter_upwards [w.localInverse_unique (g := inv) L] with y hy
    exact hy.symm
  rw [E] at C
  have R : ∀ᶠ v in 𝓝 t, angularTime g (inv v) = v := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with v hv
    exact (spec v hv).2
  exact HasDerivAt.of_local_left_inverse C d.hasDerivAt ne R

theorem betaTimeLeft_derivative {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    HasDerivAt (betaTimeLeft g) (angularSlope g (betaTimeLeft g t))⁻¹ t :=
  branch_inverse_derivative ht isOpen_Ioo (fun _ hx => left_full hx) (fun _ => left_time_pos hg)
    (fun _ hx => (left_slope_neg hg hx).ne)
    ((angularTime_antiOn_left hg).injOn.mono Ioo_subset_Ioc_self) (fun _ => betaTimeLeft_spec hg)

theorem betaTimeRight_derivative {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    HasDerivAt (betaTimeRight g) (angularSlope g (betaTimeRight g t))⁻¹ t :=
  branch_inverse_derivative ht isOpen_Ioo (fun _ hx => right_full hx) (fun _ => right_time_pos hg)
    (fun _ hx => (right_slope_pos hg hx).ne')
    ((angularTime_monoOn_right hg).injOn.mono Ioo_subset_Ico_self) (fun _ => betaTimeRight_spec hg)

theorem betaTimeLeft_image {g : ℝ} (hg : |g| ≤ 1) :
    betaTimeLeft g '' Ioi 0 = Ioo (-(Real.pi/2)) (stationaryAngle g) := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (betaTimeLeft_spec hg ht).1
  · intro hx
    refine ⟨angularTime g x,left_time_pos hg hx,?_⟩
    obtain ⟨hx',e⟩ := betaTimeLeft_spec hg (left_time_pos hg hx)
    exact (angularTime_antiOn_left hg).injOn ⟨hx'.1,hx'.2.le⟩ ⟨hx.1,hx.2.le⟩ e

theorem betaTimeRight_image {g : ℝ} (hg : |g| ≤ 1) :
    betaTimeRight g '' Ioi 0 = Ioo (stationaryAngle g) (Real.pi/2) := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (betaTimeRight_spec hg ht).1
  · intro hx
    refine ⟨angularTime g x,right_time_pos hg hx,?_⟩
    obtain ⟨hx',e⟩ := betaTimeRight_spec hg (right_time_pos hg hx)
    exact (angularTime_monoOn_right hg).injOn ⟨hx'.1.le,hx'.2⟩ ⟨hx.1.le,hx.2⟩ e

noncomputable def realBetaDensity (g t : ℝ) : ℝ :=
  (angularSlope g (betaTimeRight g t))⁻¹-(angularSlope g (betaTimeLeft g t))⁻¹

theorem realBetaDensity_pos {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) : 0 < realBetaDensity g t :=
  sub_pos.mpr ((inv_lt_zero'.mpr (left_slope_neg hg (betaTimeLeft_spec hg ht).1)).trans
    (inv_pos.mpr (right_slope_pos hg (betaTimeRight_spec hg ht).1)))

noncomputable def angularCurvature (g x : ℝ) : ℝ := 2/(Real.cos x)^2+g*Real.sin x

theorem realBetaDensity_derivative {g t : ℝ} (hg : |g| ≤ 1) (ht : 0 < t) :
    HasDerivAt (realBetaDensity g)
      (-(angularCurvature g (betaTimeRight g t))/(angularSlope g (betaTimeRight g t))^3+
        (angularCurvature g (betaTimeLeft g t))/(angularSlope g (betaTimeLeft g t))^3) t := by
  let x := betaTimeRight g t
  let y := betaTimeLeft g t
  have hx := (betaTimeRight_spec hg ht).1
  have hy := (betaTimeLeft_spec hg ht).1
  have sx := right_slope_pos hg hx
  have sy := left_slope_neg hg hy
  have X := ((angularSlope_derivative g (right_full hx)).comp t
    (betaTimeRight_derivative hg ht)).inv sx.ne'
  have Y := ((angularSlope_derivative g (left_full hy)).comp t
    (betaTimeLeft_derivative hg ht)).inv sy.ne
  have D := X.sub Y
  change HasDerivAt (realBetaDensity g) _ t at D
  convert D using 1
  change -(angularCurvature g x)/(angularSlope g x)^3+
      angularCurvature g y/(angularSlope g y)^3 =
    -(angularCurvature g x*(angularSlope g x)⁻¹)/(angularSlope g x)^2-
      (-(angularCurvature g y*(angularSlope g y)⁻¹)/(angularSlope g y)^2)
  field_simp [show angularSlope g x ≠ 0 from sx.ne',show angularSlope g y ≠ 0 from sy.ne]
  ring

end GLZ.WaveNodes
