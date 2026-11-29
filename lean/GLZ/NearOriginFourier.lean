module

public import GLZ.WaveFourier
public import GLZ.WaveClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The Fourier representation applies throughout the first logarithmic
window. The first carrier has the correct integer phase up to the
already bounded clock correction. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.NegativeClock GLZ.PoissonWeights

theorem FourierDomain {N : ℕ} (hN : 400 ≤ N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a r) :
    r*Real.exp (1+r) < 1 ∧ 2*r ≤ logScale a r ∧ 2*r ≤ logScale a⁻¹ r := by
  have ap : 0 < a := by linarith
  have Np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn : (400:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨rSmall,H8⟩ := near_origin_size hN ha.le hr hH
  have r₀ : r ≤ 1/6400 := rSmall.trans
    (by
      have h := inv_anti₀ (by norm_num : 0 < (6400:ℝ))
        (show (6400:ℝ) ≤ 16*(N:ℝ) by linarith)
      simpa only [one_div] using h)
  have Hslow : logScale a r ≤ logScale a⁻¹ r := by
    have H := (log_normalizer_reciprocal_difference ha).1
    have kp (b : ℝ) : normalizer b ≠ 0 := (Real.exp_pos _).ne'
    simp only [logScale, Real.log_mul (kp _) hr.ne']
    linarith
  have e2 : Real.exp 2 < 8 := by
    have e : Real.exp 2 = (Real.exp 1)^2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc
      _ ≤ (11/4:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
      _ < _ := by norm_num
  have hE : Real.exp (1+r) ≤ (8:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans e2.le
  have fast : 2*r ≤ logScale a r := by
    change 8 ≤ logScale a r at H8
    linarith
  refine ⟨?_,fast,fast.trans Hslow⟩
  have B := mul_le_mul r₀ hE (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 1/6400)
  linarith

theorem clock_angle_at_fourier_probe {N j : ℕ} (hN : 400 ≤ N) (hlo : cut N < j)
    (hi : j ≤ N) {a : ℝ} (ha : 1 < a)
    (hH : Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j)) :
    let r := probe N a ha j
    shape N*Real.arctan (Real.pi/(-clock a r)) = (j:ℝ)*Real.pi := by
  let r := probe N a ha j
  let M := shape N
  let α := angle M j
  have rp : 0 < r := probe_pos N j ha
  have mp : 0 < M := by dsimp [M,shape]; positivity
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have jm : (j:ℝ) < M := by
    dsimp [M, shape]
    linarith [(show (j:ℝ) ≤ N by exact_mod_cast hi)]
  change M*Real.arctan (Real.pi/(-clock a r)) = _
  obtain ⟨rSmall,H8⟩ := near_origin_size hN ha.le rp hH
  have r1 : r ≤ 1 := by
    have Nl : 1 ≤ 16*(N:ℝ) := by
      have nn : (400:ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact rSmall.trans (inv_le_one_of_one_le₀ Nl)
  have neg : 0 < -clock a r := by
    have e := (correction_bounds (by linarith : 0 < a) rp.le).2
    unfold clock
    linarith
  have angleI := angle_mem (M := M) (j := (j:ℝ)) ⟨jp,jm⟩
  change α ∈ Set.Ioo 0 Real.pi at angleI
  have sp := Real.sin_pos_of_pos_of_lt_pi angleI.1 angleI.2
  have exactClock : clock a r = reading M j := by
    dsimp only [r,M,probe]
    rw [ite_eq_right (not_le.mpr hlo)]
    exact (radius_spec _ _).2
  have cp : 0 < Real.cos α := by
    by_contra! h
    have p := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le
      (div_nonpos_of_nonpos_of_nonneg h sp.le)
    unfold reading at exactClock
    change clock a r = -Real.pi*(Real.cos α/Real.sin α) at exactClock
    linarith
  have ah : α < Real.pi/2 := by
    by_contra! h
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [angleI.2,Real.pi_pos])).not_gt cp
  have eq : Real.pi/(-clock a r) = Real.tan α := by
    rw [exactClock, Real.tan_eq_sin_div_cos]
    change Real.pi/(-(-Real.pi*(Real.cos α/Real.sin α))) = _
    rw [neg_mul, neg_neg]
    field_simp [Real.pi_pos.ne', cp.ne', sp.ne']
  rw [eq, Real.arctan_tan (by linarith [angleI.1,Real.pi_pos]) ah]
  dsimp [α, angle]
  field_simp [mp.ne']

end GLZ.WaveNodes
