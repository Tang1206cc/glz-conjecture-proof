module

public import GLZ.NegativeRadii
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! The contour phase at a clock probe is exactly the probe index.
This normalization applies throughout both halves of the clock range. -/

@[expose] public section

namespace GLZ.NegativeClock

open Complex Set

theorem clock_probe_eq_reading {N j : ℕ} (h : cut N < j) {a : ℝ} (ha : 1 < a) :
    clock a (probe N a ha j) = reading (shape N) j := by
  unfold probe
  rw [ite_eq_right (not_le.mpr h)]
  exact (radius_spec _ _).2

theorem phase_probe_angle {N j : ℕ} (h : cut N < j) (hj : j ≤ N) {a : ℝ} (ha : 1 < a) :
    (((( -clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I)).arg = angle (shape N) j := by
  let m := shape N
  let θ := angle m j
  have jp : 0 < (j:ℝ) := by exact_mod_cast (Nat.zero_le (cut N)).trans_lt h
  have jN : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
  have jm : (j:ℝ) < m := by unfold m shape; linarith only [jN]
  have θm : θ ∈ Ioo (0:ℝ) Real.pi := angle_mem ⟨jp,jm⟩
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi θm.1 θm.2
  have R : 0 < Real.pi/Real.sin θ := div_pos Real.pi_pos sp
  have M : ((-clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I =
      ((Real.pi/Real.sin θ:ℝ):ℂ)*((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I) := by
    rw [clock_probe_eq_reading h ha]
    change ((-reading m j:ℝ):ℂ)+(Real.pi:ℂ)*I = _
    unfold reading
    change ((-(-Real.pi*(Real.cos θ/Real.sin θ)):ℝ):ℂ)+(Real.pi:ℂ)*I = _
    apply Complex.ext
    · simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
      ring
    · simp only [add_im,ofReal_im,ofReal_re,mul_im,I_im,I_re,mul_one,mul_zero,zero_mul,zero_add,add_zero]
      field_simp [sp.ne']
  rw [M,ofReal_cos,ofReal_sin]
  exact arg_mul_cos_add_sin_mul_I R ⟨by linarith only [θm.1,Real.pi_pos],θm.2.le⟩

theorem phase_probe_integer {N j : ℕ} (h : cut N < j) (hj : j ≤ N) {a : ℝ} (ha : 1 < a) :
    shape N*((((-clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I)).arg = (j:ℝ)*Real.pi := by
  rw [phase_probe_angle h hj ha]
  have mp : 0 < shape N := by unfold shape; positivity
  unfold angle
  field_simp [mp.ne'] <;> ring

theorem phase_probe_arctan {N j : ℕ} (h : cut N < j) (hj : j ≤ N) {a : ℝ} (ha : 1 < a)
    (hc : clock a (probe N a ha j) < 0) :
    shape N*Real.arctan (Real.pi/(-clock a (probe N a ha j))) = (j:ℝ)*Real.pi := by
  let z := ((-clock a (probe N a ha j):ℝ):ℂ)+(Real.pi:ℂ)*I
  have re : z.re = -clock a (probe N a ha j) := by simp [z,mul_re]
  have im : z.im = Real.pi := by simp [z,mul_im]
  have hp : 0 < z.re := re.symm ▸ neg_pos.mpr hc
  obtain ⟨l,u⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  rw [← im,← re,← Complex.tan_arg,Real.arctan_tan l u,im]
  exact phase_probe_integer h hj ha

end GLZ.NegativeClock
