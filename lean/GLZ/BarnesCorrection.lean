module

public import GLZ.BarnesImaginaryPair

/-! The periodic split leaves one absolutely integrable slow correction
on the original imaginary ray. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory Filter

noncomputable def barnesSlowCorrectionDensity (N : ℕ) (a r t : ℝ) : ℂ :=
  (Complex.exp (barnesPeriodicPhase 1 (I*(t:ℂ)))-1)*barnesSlowScaledDensity N a r t

noncomputable def barnesSplitDensity (N : ℕ) (a r t : ℝ) : ℂ :=
  I*(I*(t:ℂ))^N*barnesSplitWave a (Real.sqrt (a*r)) (I*(t:ℂ))

theorem barnesPeriodic_imaginary_one (t : ℝ) :
    barnesPeriodicPhase 1 (I*(t:ℂ)) = ((-(2*Real.pi*t):ℝ):ℂ) := by
  rw [barnesPeriodicPhase,ofReal_one,mul_one,ofReal_neg,ofReal_mul,ofReal_mul,ofReal_ofNat]
  calc
    _ = 2*(Real.pi:ℂ)*(I*I)*(t:ℂ) := by ring
    _ = _ := by rw [← pow_two,I_sq]; ring

theorem norm_barnesSlowCorrectionDensity_le {N : ℕ} {a r t : ℝ} (ht : 0 < t) :
    ‖barnesSlowCorrectionDensity N a r t‖ ≤ ‖barnesSlowScaledDensity N a r t‖ := by
  unfold barnesSlowCorrectionDensity
  rw [norm_mul,barnesPeriodic_imaginary_one,← ofReal_exp,← ofReal_one,← ofReal_sub,norm_real]
  apply mul_le_of_le_one_left (norm_nonneg _)
  have h : Real.exp (-(2*Real.pi*t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [Real.exp_pos (-(2*Real.pi*t))]

theorem barnesSlowCorrectionDensity_integrable {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) : IntegrableOn (barnesSlowCorrectionDensity N a r) (Ioi 0) := by
  have i := barnesSlowScaledDensity_integrable hN ha hr
  have E : Continuous (fun t : ℝ => Complex.exp (barnesPeriodicPhase 1 (I*(t:ℂ)))-1) := by
    unfold barnesPeriodicPhase
    fun_prop
  apply i.norm.mono' (E.aestronglyMeasurable.mul i.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact norm_barnesSlowCorrectionDensity_le ht

theorem barnesSplitDensity_eq (N : ℕ) (a r t : ℝ) :
    barnesSplitDensity N a r t =
      barnesBackDensity N a r t+barnesSlowScaledDensity N a r t+barnesSlowCorrectionDensity N a r t := by
  simp only [barnesSplitDensity,barnesBackDensity,barnesSlowScaledDensity,barnesSlowCorrectionDensity,
    barnesSplitWave]
  ring

theorem barnesSplitDensity_integrable {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) : IntegrableOn (barnesSplitDensity N a r) (Ioi 0) := by
  rw [show barnesSplitDensity N a r = _ from funext (barnesSplitDensity_eq N a r)]
  exact ((barnesBackDensity_integrable hN ha hr).add (barnesSlowScaledDensity_integrable hN ha hr)).add
    (barnesSlowCorrectionDensity_integrable hN ha hr)

theorem barnesRawPair_eq_split_sub {N : ℕ} (hN : 0 < N) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    barnesRawPair N a r =
      (∫ t in Ioi (0:ℝ), barnesSplitDensity N a r t)-
        (∫ t in Ioi (0:ℝ), barnesSlowCorrectionDensity N a r t) := by
  unfold barnesRawPair
  simp_rw [barnesSplitDensity_eq]
  have i : IntegrableOn (fun t => barnesBackDensity N a r t+barnesSlowScaledDensity N a r t) (Ioi 0) :=
    (barnesBackDensity_integrable hN ha hr).add (barnesSlowScaledDensity_integrable hN ha hr)
  rw [integral_add i (barnesSlowCorrectionDensity_integrable hN ha hr),add_sub_cancel_right]

end GLZ.WaveNodes
