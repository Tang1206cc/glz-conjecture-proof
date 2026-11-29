module

public import GLZ.GammaLaplace
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! An analytic change of scale for a bounded Laplace amplitude, including
the boundary ray on the imaginary axis. -/

@[expose] public section

namespace GLZ

open Complex Set MeasureTheory Filter Metric
open scoped Topology

noncomputable def rotatedIntegrand (f : ℂ → ℂ) (n : ℕ) (w z : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^n*Complex.exp (-(w*z)*(t:ℂ))*f (z*(t:ℂ))

noncomputable def rotatedLaplace (f : ℂ → ℂ) (n : ℕ) (w z : ℂ) : ℂ :=
  z^(n+1)*(∫ t in Ioi (0:ℝ), rotatedIntegrand f n w z t)

private theorem re_mul_real (z : ℂ) (t : ℝ) : (z*(t:ℂ)).re = z.re*t := by
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]

private theorem rotated_measurable {f : ℂ → ℂ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (n : ℕ) (w : ℂ) {z : ℂ} (hz : 0 ≤ z.re) (nz : z ≠ 0) :
    AEStronglyMeasurable (rotatedIntegrand f n w z) (volume.restrict (Ioi 0)) := by
  have c : ContinuousOn (fun t : ℝ => f (z*(t:ℂ))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have R : 0 ≤ (z*(t:ℂ)).re := by rw [re_mul_real]; positivity
    have N : z*(t:ℂ) ≠ 0 := mul_ne_zero nz (ofReal_ne_zero.mpr ht.ne')
    have D : ContinuousAt (fun u : ℝ => z*(u:ℂ)) t := by fun_prop
    exact (ContinuousAt.comp (f := fun u : ℝ => z*(u:ℂ))
      (df R N).continuousAt D).continuousWithinAt
  unfold rotatedIntegrand
  refine (Continuous.aestronglyMeasurable ?_).mul (c.aestronglyMeasurable measurableSet_Ioi)
  fun_prop

private theorem rotated_bound {f : ℂ → ℂ} {C : ℝ}
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z : ℂ} (hz : 0 ≤ z.re) (zn : z ≠ 0) {d t : ℝ} (h : d ≤ (w*z).re) (ht : 0 < t) :
    ‖rotatedIntegrand f n w z t‖ ≤ C*(t^n*Real.exp (-d*t)) := by
  have R : 0 ≤ (z*(t:ℂ)).re := by rw [re_mul_real]; positivity
  have N : z*(t:ℂ) ≠ 0 := mul_ne_zero zn (ofReal_ne_zero.mpr ht.ne')
  have M : Real.exp (-(w*z).re*t) ≤ Real.exp (-d*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) ht.le)
  rw [rotatedIntegrand,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_exp,
    re_mul_real,neg_re]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left M (pow_nonneg ht.le _))
    (bf R N) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem rotated_majorant (n : ℕ) (C : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => C*(t^n*Real.exp (-d*t))) (volume.restrict (Ioi 0)) := by
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using
    (GammaLaplace.gamma_majorant (m := (n:ℝ)+1) (by positivity) hd).const_mul C

theorem rotatedIntegrand_integrable {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z : ℂ} (hz : 0 ≤ z.re) (hN : z ≠ 0) (hw : 0 < (w*z).re) :
    IntegrableOn (rotatedIntegrand f n w z) (Ioi 0) := by
  apply (rotated_majorant n C hw).mono' (rotated_measurable df n w hz hN)
  filter_upwards [ae_restrict_mem measurableSet_Ioi (s := Ioi (0:ℝ)) (μ := volume)]
    with t (ht : 0 < t)
  exact rotated_bound bf n hz hN le_rfl ht

private theorem rotatedLaplace_diffAt {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z : ℂ} (hz : 0 < z.re) (hwz : 0 < (w*z).re) :
    DifferentiableAt ℂ (rotatedLaplace f n w) z := by
  let d := (w*z).re/2
  let U := {v : ℂ | 0 < v.re ∧ d < (w*v).re}
  have dp : 0 < d := by dsimp [d]; positivity
  have O : IsOpen U := (isOpen_re_gt 0).inter
    (isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id)))
  obtain ⟨r,rp,hr⟩ := Metric.isOpen_iff.mp O z (show z ∈ U by
    change 0 < z.re ∧ d < (w*z).re
    exact ⟨hz,by dsimp [d]; linarith⟩)
  let δ := r/2
  have δp : 0 < δ := by dsimp [δ]; positivity
  have sub : ball z (2*δ) ⊆ U := by dsimp only [δ]; rwa [show 2*(r/2) = r by ring]
  have V {v : ℂ} (hv : v ∈ ball z (2*δ)) : 0 < v.re ∧ d < (w*v).re := sub hv
  have Z {v : ℂ} (hv : v ∈ ball z (2*δ)) : v ≠ 0 :=
    fun e => (V hv).1.ne' (by rw [e,zero_re])
  unfold rotatedLaplace
  apply (differentiableAt_id.pow _).mul
  apply differentiableAt_integral_of_dominated_holomorphic δp (B := fun t => C*(t^n*Real.exp (-d*t)))
  · exact fun v hv => rotated_measurable df n w (V hv).1.le (Z hv)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t) v hv
    have p : 0 ≤ (v*(t:ℂ)).re := by rw [re_mul_real]; exact mul_nonneg (V hv).1.le ht.le
    have H : DifferentiableAt ℂ (fun u => f (u*(t:ℂ))) v :=
      (df p (mul_ne_zero (Z hv) (ofReal_ne_zero.mpr ht.ne'))).comp v
        (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => u*(t:ℂ)) v)
    exact ((by fun_prop : DifferentiableAt ℂ
      (fun v => (t:ℂ)^n*Complex.exp (-(w*v)*(t:ℂ))) v).mul H).differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t) v hv
    exact rotated_bound bf n (V hv).1.le (Z hv) (V hv).2.le ht
  · exact rotated_majorant n C dp

theorem rotatedLaplace_real_scale (f : ℂ → ℂ) (n : ℕ) (w z : ℂ) {x : ℝ} (hx : 0 < x) :
    rotatedLaplace f n w ((x:ℂ)*z) = rotatedLaplace f n w z := by
  let G := rotatedIntegrand f n w z
  have E (t : ℝ) : G (x*t) = (x:ℂ)^n*rotatedIntegrand f n w ((x:ℂ)*z) t := by
    unfold G rotatedIntegrand
    rw [ofReal_mul,mul_pow,
      show -(w*z)*((x:ℂ)*(t:ℂ)) = -(w*((x:ℂ)*z))*(t:ℂ) by ring,
      show z*((x:ℂ)*(t:ℂ)) = ((x:ℂ)*z)*(t:ℂ) by ring]
    ring
  have J : (x:ℂ)*(∫ t in Ioi (0:ℝ), G (x*t)) = ∫ t in Ioi (0:ℝ), G t := by
    simpa only [mul_zero,Complex.real_smul] using integral_comp_mul_left_Ioi' G 0 hx
  unfold rotatedLaplace
  calc
    _ = z^(n+1)*((x:ℂ)*(∫ t in Ioi (0:ℝ), (x:ℂ)^n*rotatedIntegrand f n w ((x:ℂ)*z) t)) := by
      rw [integral_const_mul,mul_pow,pow_succ' (x:ℂ)]
      ring
    _ = _ := by simp_rw [← E,J]; rfl

private theorem rotatedLaplace_open {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z z₀ : ℂ} (hz₀ : 0 < z₀.re) (hw₀ : 0 < (w*z₀).re)
    (hz : 0 < z.re) (hwz : 0 < (w*z).re) :
    rotatedLaplace f n w z = rotatedLaplace f n w z₀ := by
  let U := {v : ℂ | 0 < v.re ∧ 0 < (w*v).re}
  have O : IsOpen U := (isOpen_re_gt 0).inter
    (isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul continuous_id)))
  have H : Convex ℝ U := by
    intro a (ha : 0 < a.re ∧ 0 < (w*a).re) b (hb : 0 < b.re ∧ 0 < (w*b).re) x y hx hy P
    have W : w*(x • a+y • b) = (x:ℂ)*(w*a)+(y:ℂ)*(w*b) := by
      simp only [Complex.real_smul]
      ring
    have hxp : 0 < x ∨ 0 < y := by by_contra! h; linarith
    change 0 < (x • a+y • b).re ∧ 0 < (w*(x • a+y • b)).re
    rw [W]
    have F (s : ℝ) (t : ℂ) : ((s:ℂ)*t).re = s*t.re := by
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    simp only [Complex.real_smul,add_re,F]
    rcases hxp with hp | hp
    · exact ⟨add_pos_of_pos_of_nonneg (mul_pos hp ha.1) (mul_nonneg hy hb.1.le),
        add_pos_of_pos_of_nonneg (mul_pos hp ha.2) (mul_nonneg hy hb.2.le)⟩
    · exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg hx ha.1.le) (mul_pos hp hb.1),
        add_pos_of_nonneg_of_pos (mul_nonneg hx ha.2.le) (mul_pos hp hb.2)⟩
  have d : AnalyticOnNhd ℂ (rotatedLaplace f n w) U := by
    apply DifferentiableOn.analyticOnNhd _ O
    intro t (ht : 0 < t.re ∧ 0 < (w*t).re)
    exact (rotatedLaplace_diffAt df bf n ht.1 ht.2).differentiableWithinAt
  have baseU : z₀ ∈ U := ⟨hz₀,hw₀⟩
  have nz : z₀ ≠ 0 := fun e => hz₀.ne' (by rw [e,zero_re])
  have l : Tendsto (fun t : ℝ => (t:ℂ)*z₀) (𝓝[≠] 1) (𝓝[≠] z₀) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [ofReal_one,one_mul] using (continuous_ofReal.mul_const z₀).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (1:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (a := (1:ℝ)) (s := ({1}ᶜ : Set ℝ))] with t ht
      simp only [mem_compl_iff,mem_singleton_iff] at ht ⊢
      intro e
      have c : (t:ℂ) = 1 := mul_right_cancel₀ nz (by simpa only [one_mul] using e)
      exact ht (by exact_mod_cast c)
  have E : ∃ᶠ t in 𝓝[≠] z₀, rotatedLaplace f n w t = rotatedLaplace f n w z₀ :=
    l.frequently (((eventually_gt_nhds (one_pos : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).mono
      (fun t ht => rotatedLaplace_real_scale f n w z₀ ht)).frequently
  exact d.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const H.isPreconnected baseU E ⟨hz,hwz⟩

/-- Two scales in the right half-plane give the same integral when the
combined exponential decays on both rays. The target may lie on its boundary. -/
theorem rotatedLaplace_eq_from {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z z₀ : ℂ} (hz₀ : 0 < z₀.re) (hw₀ : 0 < (w*z₀).re)
    (hz : 0 ≤ z.re) (hwz : 0 < (w*z).re) :
    rotatedLaplace f n w z = rotatedLaplace f n w z₀ := by
  let r (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹
  let v (k : ℕ) : ℂ := z+(r k:ℂ)*z₀
  let μ := volume.restrict (Ioi (0:ℝ))
  have rp (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have zp : z ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_re] at hwz
    exact (lt_irrefl _ hwz)
  have vp (k : ℕ) : 0 < (v k).re := by
    simp only [v,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_nonneg_of_pos hz (mul_pos (rp k) hz₀)
  have vn (k : ℕ) : v k ≠ 0 := fun h => (vp k).ne' (by rw [h,zero_re])
  have wz (k : ℕ) : (w*z).re ≤ (w*v k).re := by
    have e : ((r k:ℂ)*(w*z₀)).re = r k*(w*z₀).re := by
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    rw [show w*v k = w*z+(r k:ℂ)*(w*z₀) by unfold v; ring,add_re,e]
    exact le_add_of_nonneg_right (mul_nonneg (rp k).le hw₀.le)
  have R : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have L : Tendsto v atTop (𝓝 z) := by
    have H := ((continuous_ofReal.tendsto (0:ℝ)).comp R).mul_const z₀
    simpa only [v,Function.comp_def,ofReal_zero,zero_mul,add_zero] using
      ((tendsto_const_nhds (x := z)).add H)
  have P : ∀ᵐ t ∂μ, Tendsto (fun k => rotatedIntegrand f n w (v k) t) atTop
      (𝓝 (rotatedIntegrand f n w z t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with t (ht : 0 < t)
    have S : ContinuousAt (fun u => f (u*(t:ℂ))) z := by
      have pos : 0 ≤ (z*(t:ℂ)).re := by rw [re_mul_real]; exact mul_nonneg hz ht.le
      have D : ContinuousAt (fun u : ℂ => u*(t:ℂ)) z := by fun_prop
      exact ContinuousAt.comp (f := fun u : ℂ => u*(t:ℂ))
        (df pos (mul_ne_zero zp (ofReal_ne_zero.mpr ht.ne'))).continuousAt D
    have F : ContinuousAt (fun u => rotatedIntegrand f n w u t) z := by
      unfold rotatedIntegrand
      exact (by fun_prop : ContinuousAt (fun u => (t:ℂ)^n*Complex.exp (-(w*u)*(t:ℂ))) z).mul S
    exact F.tendsto.comp L
  have D := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := rotatedIntegrand f n w z) (F := fun k => rotatedIntegrand f n w (v k))
    (fun t => C*(t^n*Real.exp (-(w*z).re*t)))
    (fun k => rotated_measurable df n w (vp k).le (vn k))
    (rotated_majorant n C hwz)
    (fun k => (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      rotated_bound bf n (vp k).le (vn k) (wz k) ht) P
  have T : Tendsto (fun k => rotatedLaplace f n w (v k)) atTop (𝓝 (rotatedLaplace f n w z)) :=
    (L.pow _).mul D
  have Cst : (fun k => rotatedLaplace f n w (v k)) = fun _ => rotatedLaplace f n w z₀ :=
    funext fun k => rotatedLaplace_open df bf n hz₀ hw₀ (vp k) (hwz.trans_le (wz k))
  rw [Cst] at T
  exact tendsto_nhds_unique tendsto_const_nhds T |>.symm

theorem rotatedLaplace_eq {f : ℂ → ℂ} {C : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ C)
    (n : ℕ) {w z : ℂ} (hw : 0 < w.re) (hz : 0 ≤ z.re) (hwz : 0 < (w*z).re) :
    rotatedLaplace f n w z = rotatedLaplace f n w 1 :=
  rotatedLaplace_eq_from df bf n (by simp) (by simpa only [mul_one] using hw) hz hwz

theorem laplace_quarter_turn {f : ℂ → ℂ} {M : ℝ}
    (df : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → DifferentiableAt ℂ f z)
    (bf : ∀ {z : ℂ}, 0 ≤ z.re → z ≠ 0 → ‖f z‖ ≤ M)
    (n : ℕ) {c : ℂ} (hr : 0 < c.re) (hi : 0 < c.im) :
    (∫ t in Ioi (0:ℝ), (t:ℂ)^n*Complex.exp (-c*(t:ℂ))*f (I*(t:ℂ))) =
      (-I)^(n+1)*(∫ t in Ioi (0:ℝ), (t:ℂ)^n*Complex.exp ((I*c)*(t:ℂ))*f (t:ℂ)) := by
  let w := -I*c
  have W : 0 < w.re := by
    simpa only [w,mul_re,neg_re,neg_im,I_re,I_im,neg_zero,neg_one_mul,zero_mul,zero_sub,neg_neg] using hi
  have Eq : w*I = c := by
    have h : (-I)*I = 1 := by rw [neg_mul,← pow_two,I_sq,neg_neg]
    rw [show w*I = ((-I)*I)*c by unfold w; ring,h,one_mul]
  have H := rotatedLaplace_eq df bf n W (z := I) (by simp) (Eq ▸ hr)
  rw [rotatedLaplace,rotatedLaplace] at H
  simp only [rotatedIntegrand,Eq,one_pow,one_mul,mul_one] at H
  simp only [w,neg_mul,neg_neg] at H
  rw [← H,← mul_assoc,← mul_pow,neg_mul,← pow_two,I_sq,neg_neg,one_pow,one_mul]
  simp only [neg_mul]

end GLZ
