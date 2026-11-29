module

public import GLZ.BetaDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Both inverse branches increase with the Beta parameter. The left
branch decreases with time and the right branch increases. This gives
one-sided bounds on each rectangular parameter cell from its corners. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set

theorem betaStationary_abs_lt_one (g : ℝ) : |betaStationary g| < 1 := by
  have q : (betaStationary g)^2 < (1:ℝ)^2 := by
    rw [one_pow]
    exact sub_pos.mp (betaStationary_spec g).1
  simpa only [abs_one] using sq_lt_sq.mp q

theorem betaStationary_mono {g h : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) :
    betaStationary g ≤ betaStationary h := by
  let x := betaStationary g
  let y := betaStationary h
  have yp : 0 ≤ y := by
    have hp := hg.trans gh
    unfold y betaStationary
    positivity
  have hp := hg.trans gh
  obtain ⟨X,ex,_⟩ := betaStationary_spec g
  obtain ⟨Y,ey,_⟩ := betaStationary_spec h
  change 0 < 1-x^2 at X
  change g*(1-x^2) = 2*x at ex
  change h*(1-y^2) = 2*y at ey
  change x ≤ y
  by_contra! Q
  have d := pow_le_pow_left₀ yp Q.le 2
  have L := mul_le_mul_of_nonneg_right gh X.le
  have R := mul_le_mul_of_nonneg_left (sub_le_sub_left d 1) hp
  linarith only [L,R,ex,ey,Q]

private theorem sin_stationaryAngle (g : ℝ) :
    Real.sin (stationaryAngle g) = betaStationary g := by
  have h := abs_lt.mp (betaStationary_abs_lt_one g)
  exact Real.sin_arcsin h.1.le h.2.le

private theorem stationaryAngle_mono {g h : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) :
    stationaryAngle g ≤ stationaryAngle h :=
  Real.monotone_arcsin (betaStationary_mono hg gh)

private theorem angularTime_compare {g h x : ℝ}
    (hs : 0 ≤ (h-g)*(betaStationary g-Real.sin x)) :
    angularTime g x ≤ angularTime h x := by
  have z : (betaStationary g)^2 < 1 := sub_pos.mp (betaStationary_spec g).1
  have q := betaPeak_majorizes (g := h) z
  have p := (betaStationary_spec g).2.2
  unfold angularTime
  linarith only [q,p,hs]

private theorem sin_mono_open {x y : ℝ}
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (hy : y ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (h : x ≤ y) : Real.sin x ≤ Real.sin y :=
  Real.monotoneOn_sin (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) h

theorem betaTimeLeft_parameter_mono {g h t : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) (hh : |h| ≤ 1)
    (ht : 0 < t) : betaTimeLeft g t ≤ betaTimeLeft h t := by
  have G : |g| ≤ 1 := by rw [abs_of_nonneg hg]; exact gh.trans ((le_abs_self _).trans hh)
  let x := betaTimeLeft g t
  let y := betaTimeLeft h t
  have SA := stationaryAngle_mono hg gh
  obtain ⟨hx,xt⟩ := betaTimeLeft_spec G ht
  obtain ⟨hy,yt⟩ := betaTimeLeft_spec hh ht
  have X : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨hx.1,hx.2.trans (stationaryAngle_spec g).1.2⟩
  have Si := sin_mono_open X (stationaryAngle_spec g).1 hx.2.le
  rw [sin_stationaryAngle] at Si
  have L := angularTime_compare (mul_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr Si))
  change angularTime g x ≤ angularTime h x at L
  change angularTime g x = t at xt
  change angularTime h y = t at yt
  change x ≤ y
  by_contra! Q
  have R := angularTime_antiOn_left hh (show y ∈ Ioc (-(Real.pi/2)) (stationaryAngle h) from ⟨hy.1,hy.2.le⟩)
    (show x ∈ Ioc (-(Real.pi/2)) (stationaryAngle h) from ⟨hx.1,hx.2.le.trans SA⟩) Q
  linarith only [xt,yt,L,R]

theorem betaTimeRight_parameter_mono {g h t : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) (hh : |h| ≤ 1)
    (ht : 0 < t) : betaTimeRight g t ≤ betaTimeRight h t := by
  have G : |g| ≤ 1 := by rw [abs_of_nonneg hg]; exact gh.trans ((le_abs_self _).trans hh)
  let x := betaTimeRight g t
  let y := betaTimeRight h t
  have SA := stationaryAngle_mono hg gh
  obtain ⟨hx,xt⟩ := betaTimeRight_spec G ht
  obtain ⟨hy,yt⟩ := betaTimeRight_spec hh ht
  have Y : y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨(stationaryAngle_spec h).1.1.trans hy.1,hy.2⟩
  have Si := sin_mono_open (stationaryAngle_spec h).1 Y hy.1.le
  rw [sin_stationaryAngle] at Si
  have L := angularTime_compare (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr gh) (sub_nonpos.mpr Si))
  change angularTime h y ≤ angularTime g y at L
  change angularTime g x = t at xt
  change angularTime h y = t at yt
  change x ≤ y
  by_contra! Q
  have R := angularTime_monoOn_right G (show y ∈ Ico (stationaryAngle g) (Real.pi/2) from ⟨SA.trans hy.1.le,hy.2⟩)
    (show x ∈ Ico (stationaryAngle g) (Real.pi/2) from ⟨hx.1.le,hx.2⟩) Q
  linarith only [xt,yt,L,R]

theorem betaTimeLeft_time_antitone {g : ℝ} (hg : |g| ≤ 1) :
    AntitoneOn (betaTimeLeft g) (Ioi 0) := by
  intro t ht u hu htu
  obtain ⟨hx,xt⟩ := betaTimeLeft_spec hg ht
  obtain ⟨hy,yt⟩ := betaTimeLeft_spec hg hu
  by_contra! h
  have R := angularTime_antiOn_left hg ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ h
  rw [xt,yt] at R
  exact not_lt_of_ge htu R

theorem betaTimeRight_time_monotone {g : ℝ} (hg : |g| ≤ 1) :
    MonotoneOn (betaTimeRight g) (Ioi 0) := by
  intro t ht u hu htu
  obtain ⟨hx,xt⟩ := betaTimeRight_spec hg ht
  obtain ⟨hy,yt⟩ := betaTimeRight_spec hg hu
  by_contra! h
  have R := angularTime_monoOn_right hg ⟨hy.1.le,hy.2⟩ ⟨hx.1.le,hx.2⟩ h
  rw [xt,yt] at R
  exact not_lt_of_ge htu R

noncomputable def realBetaTime (g z : ℝ) : ℝ :=
  betaPeak g-g*z-Real.log (1-z^2)

theorem realBetaTime_eq_angular (g x : ℝ) :
    realBetaTime g (Real.sin x) = angularTime g x := by
  have C : 1-(Real.sin x)^2 = (Real.cos x)^2 := by linarith only [Real.sin_sq_add_cos_sq x]
  unfold realBetaTime angularTime
  rw [C,Real.log_pow]
  norm_num

end GLZ.WaveNodes
