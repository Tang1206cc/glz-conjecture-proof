module

public import GLZ.BetaNormalizedDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The integrable variation remaining after the leading stationary
density is removed, on the first interval of the negative-axis estimate. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter MeasureTheory
open scoped Topology

noncomputable def normalizedBetaErrorSlope (g t : ℝ) : ℝ :=
  deriv (realBetaDensity g) t/betaDensityLeading g+1/(2*t*Real.sqrt t)

theorem normalizedBetaErrorSlope_small {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (hU : t < 1/256) :
    |normalizedBetaErrorSlope g t| ≤ (39/10)/Real.sqrt t := by
  let A := betaDensityLeading g
  let f := normalizedBetaLocal g
  let d := deriv f t
  let s := Real.sqrt t
  have sp : 0 < s := Real.sqrt_pos.mpr ht
  have Ap : 0 < A := betaDensityLeading_pos g
  have P : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith [hg.2]
  have ef : (fun u => realBetaDensity g u/A) =ᶠ[𝓝 t] fun u => f u/Real.sqrt u := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) (1/256) from ⟨ht,hU⟩)]
      with u hu
    have h := realBetaDensity_normalized hg hu.1 hu.2
    have up := Real.sqrt_pos.mpr hu.1
    apply (eq_div_iff up.ne').mpr
    calc
      _ = Real.sqrt u*realBetaDensity g u/A := by ring
      _ = _ := h
  obtain ⟨df,bf⟩ := normalizedBetaLocal_derivative hg ht.le hU.le
  have b₀ := normalizedBetaLocal_sub_one hg ht.le hU.le
  have DR := ((realBetaDensity_derivative P ht).differentiableAt.hasDerivAt.div_const A).deriv
  have FL := (df.hasDerivAt.div (Real.hasDerivAt_sqrt ht.ne') sp.ne').deriv
  change deriv (fun u => f u/Real.sqrt u) t = (d*s-f t*(1/(2*s)))/s^2 at FL
  have I : deriv (realBetaDensity g) t/A = d/s-f t/(2*t*s) := by
    rw [← DR,ef.deriv_eq,FL]
    have h : s^2 = t := Real.sq_sqrt ht.le
    rw [← h]
    field_simp [sp.ne']
  change |deriv (realBetaDensity g) t/A+1/(2*t*s)| ≤ (39/10)/s
  rw [I,show d/s-f t/(2*t*s)+1/(2*t*s) = d/s+(1-f t)/(2*t*s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos sp,abs_of_pos (by positivity : 0 < 2*t*s),abs_sub_comm 1]
  have E := add_le_add (div_le_div_of_nonneg_right bf sp.le)
    (div_le_div_of_nonneg_right b₀ (by positivity : 0 ≤ 2*t*s))
  apply E.trans_eq
  field_simp [ht.ne',sp.ne']
  ring

theorem normalizedBetaErrorSlope_small_integral {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Ioo 0 (1/256)) ∧
    (∫ t in Ioo 0 (1/256), |normalizedBetaErrorSlope g t|) ≤ 39/80 := by
  let S := Ioo (0:ℝ) (1/256)
  let h (t : ℝ) := (39/10:ℝ)*t^(-1/2:ℝ)
  have e (t : ℝ) (ht : 0 ≤ t) : h t = (39/10)/Real.sqrt t := by
    unfold h
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg ht,Real.sqrt_eq_rpow,div_eq_mul_inv (39/10:ℝ)]
  have p : (0:ℝ) < 1/256 := by norm_num
  have H : IntegrableOn h S :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff p).mpr (by norm_num : (-1:ℝ) < -1/2)).const_mul _
  have M : Measurable (fun t => |normalizedBetaErrorSlope g t|) := by
    unfold normalizedBetaErrorSlope
    have E : Measurable (fun t : ℝ => 1/(2*t*Real.sqrt t)) := by fun_prop
    exact continuous_abs.measurable.comp (((measurable_deriv (realBetaDensity g)).div_const _).add E)
  have minor (t : ℝ) (ht : t ∈ S) : |normalizedBetaErrorSlope g t| ≤ h t := by
    rw [e t ht.1.le]
    exact normalizedBetaErrorSlope_small hg ht.1 ht.2
  have I : IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) S :=
    H.mono' M.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => by
        rw [Real.norm_eq_abs,abs_abs]
        exact minor t ht)
  refine ⟨I,(setIntegral_mono_on I H measurableSet_Ioo minor).trans_eq ?_⟩
  unfold S h
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le p.le,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -1/2))]
  norm_num only [show (-1/2:ℝ)+1 = 1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),sub_zero]

end GLZ.WaveNodes
