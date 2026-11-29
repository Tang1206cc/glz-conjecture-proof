module

public import GLZ.Oscillation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The phase used for the negative spectral zeros. Positive radii are
parametrized by the real clock; the inverse and its ordering are exact. -/

@[expose] public section

namespace GLZ.NegativeClock

open Set Real MeasureTheory

/-- Positive spectral parameters have a unique representative a>1 with
c=a/(a-1)². -/
theorem parameter {c : ℝ} (hc : 0 < c) : ∃! a : ℝ, 1 < a ∧ c = a/(a-1)^2 := by
  let b := Real.sqrt (1+4*c)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsq : b^2 = 1+4*c := Real.sq_sqrt (by positivity)
  let a := 1+(1+b)/(2*c)
  have ha : 1 < a := lt_add_of_pos_right _ (div_pos (by positivity) (by positivity))
  have hpoly : c*(a-1)^2 = a := by
    dsimp only [a]
    field_simp
    nlinarith [hsq]
  refine ⟨a,⟨ha,(eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr ha.ne'))).mpr hpoly⟩,?_⟩
  rintro t ⟨ht,he⟩
  have hpolyt := (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr ht.ne'))).mp he
  have hfac : (t-a)*(c*(t-1)+c*(a-1)-1) = 0 := by linear_combination hpolyt-hpoly
  have hp : 0 < c*(t-1)+c*(a-1)-1 := by
    have ht' : 1 < c*(t-1) := by
      have h : 0 < (t-1)*(c*(t-1)-1) := by nlinarith [hpolyt]
      exact sub_pos.mp (pos_of_mul_pos_right h (by linarith))
    nlinarith [mul_pos hc (sub_pos.mpr ha)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hp.ne')

noncomputable def normalizer (a : ℝ) : ℝ :=
  Real.exp (2-(1+a)*Real.log (1+1/a))

theorem normalizer_ge_one {a : ℝ} (ha : 1 ≤ a) : 1 ≤ normalizer a := by
  have ha' : 0 < a := by linarith
  have hx : 0 < 1+(1:ℝ)/a := by positivity
  have h := Real.log_le_sub_one_of_pos hx
  have hu : (1+a)*(1/a) ≤ 2 := by
    rw [one_div,mul_inv_le_iff₀ ha']
    linarith
  apply Real.one_le_exp_iff.mpr
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1+a)]

noncomputable def rate (a r : ℝ) : ℝ :=
  2*a / ((1+a)*(1+Real.sqrt (1+4*a*r/(1+a)^2)))

private theorem rate_cont {a : ℝ} (ha : 0 < a) : Continuous (rate a) := by
  unfold rate
  fun_prop (disch := first | positivity | (intro x; positivity))

private theorem rate_nonneg {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 ≤ rate a r := by
  unfold rate
  positivity

theorem rate_le_one {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : rate a r ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1+4*a*r/(1+a)^2) := Real.one_le_sqrt.mpr (by
    have : 0 ≤ 4*a*r/(1+a)^2 := by positivity
    linarith)
  apply (div_le_one (by positivity : 0 < (1+a)*(1+Real.sqrt (1+4*a*r/(1+a)^2)))).mpr
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h)]

noncomputable def correction (a r : ℝ) : ℝ := ∫ t in (0:ℝ)..r, rate a t

theorem correction_bounds {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    0 ≤ correction a r ∧ correction a r ≤ r := by
  refine ⟨intervalIntegral.integral_nonneg_of_forall hr (rate_nonneg ha),?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) hr
    ((rate_cont ha).intervalIntegrable 0 r) (continuous_const.intervalIntegrable 0 r)
    (g := fun _ => (1:ℝ)) (fun t ht => rate_le_one ha ht.1)
  simpa [correction] using h

private theorem correction_monotone {a : ℝ} (ha : 0 < a) : Monotone (correction a) := by
  intro r s hrs
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((rate_cont ha).intervalIntegrable 0 r)
    ((rate_cont ha).intervalIntegrable r s)
  have hn := intervalIntegral.integral_nonneg_of_forall (μ := volume) hrs (rate_nonneg ha)
  unfold correction
  linarith

noncomputable def clock (a r : ℝ) : ℝ := Real.log (normalizer a*r) + correction a r

theorem clock_strictMono {a : ℝ} (ha : 0 < a) : StrictMonoOn (clock a) (Ioi 0) := by
  intro r hr s hs hrs
  have hK := Real.exp_pos (2-(1+a)*Real.log (1+1/a))
  exact add_lt_add_of_lt_of_le (Real.strictMonoOn_log (mul_pos hK hr) (mul_pos hK hs)
    (mul_lt_mul_of_pos_left hrs hK)) (correction_monotone ha hrs.le)

private theorem clock_cont {a : ℝ} (ha : 0 < a) : ContinuousOn (clock a) (Ioi 0) := by
  have hK : 0 < normalizer a := Real.exp_pos _
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (fun u v => (rate_cont ha).intervalIntegrable u v) 0
  exact (continuousOn_const.mul continuousOn_id).log (fun r hr => (mul_pos hK hr).ne') |>.add h.continuousOn

/-- Every real clock reading is attained at exactly one positive radius. -/
theorem exists_unique_radius {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∃! r : ℝ, 0 < r ∧ clock a r = u := by
  let K := normalizer a
  have hK : 0 < K := Real.exp_pos _
  let l := min 1 (Real.exp (u-2)/K)
  let b := max (l+1) (Real.exp (u+1)/K)
  have hl : 0 < l := lt_min zero_lt_one (div_pos (Real.exp_pos _) hK)
  have hlb : l < b := lt_of_lt_of_le (by linarith : l < l+1) (le_max_left ..)
  have hr : 0 < b := hl.trans hlb
  have hlu : K*l ≤ Real.exp (u-2) :=
    (le_div_iff₀ hK).mp (min_le_right _ _) |> (by simpa [mul_comm] using ·)
  have hbu : Real.exp (u+1) ≤ K*b :=
    (div_le_iff₀ hK).mp (le_max_right _ _) |> (by simpa [mul_comm] using ·)
  have hh₁ := Real.log_le_log (mul_pos hK hl) hlu
  have hh₂ := Real.log_le_log (Real.exp_pos _) hbu
  rw [Real.log_exp] at hh₁ hh₂
  have lc := (correction_bounds ha hl.le).2
  have bc := (correction_bounds ha hr.le).1
  have hl1 : l ≤ 1 := min_le_left _ _
  have h₁ : clock a l < u := by change Real.log (K*l)+correction a l < u; linarith
  have h₂ : u < clock a b := by change u < Real.log (K*b)+correction a b; linarith
  obtain ⟨r,rmem,he⟩ := intermediate_value_Ioo hlb.le
    ((clock_cont ha).mono (fun x hx => hl.trans_le hx.1)) ⟨h₁,h₂⟩
  have hr' := hl.trans rmem.1
  exact ⟨r,⟨hr',he⟩,fun y hy => (clock_strictMono ha).injOn hy.1 hr' (hy.2.trans he.symm)⟩

noncomputable def radius (a : ℝ) (ha : 0 < a) (u : ℝ) : ℝ :=
  (exists_unique_radius ha u).choose

theorem radius_spec {a : ℝ} (ha : 0 < a) (u : ℝ) :
    0 < radius a ha u ∧ clock a (radius a ha u) = u :=
  (exists_unique_radius ha u).choose_spec.1

theorem radius_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (radius a ha) := by
  intro u v huv
  have hu := radius_spec ha u
  have hv := radius_spec ha v
  apply (clock_strictMono ha).lt_iff_lt hu.1 hv.1 |>.mp
  rwa [hu.2,hv.2]

end GLZ.NegativeClock
