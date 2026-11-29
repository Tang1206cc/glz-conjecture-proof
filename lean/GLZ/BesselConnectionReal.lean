module

public import GLZ.BesselExponentialIntegral
public import GLZ.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The Gamma boundary values identify the exponential integral with a
difference of the two Frobenius series on the positive real axis. -/

@[expose] public section

namespace GLZ.WaveNodes

open Set Filter
open scoped Topology

private theorem bessel_rpow_shift {a x : ℝ} (hx : 0 < x) :
    x^(a-1)*x = x^a := by
  calc
    _ = x^(a-1)*x^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel]

private theorem bessel_rpow_deriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun v : ℝ => v^a) (a*x^(a-1)) x := by
  have e := (hasDerivAt_id x).rpow_const (p := a) (Or.inl hx.ne')
  simpa only [id_eq,one_mul,mul_one] using e

private theorem bessel_series_limit (b : ℝ) :
    Tendsto (realBesselSeries b) (𝓝[>] 0) (𝓝 (Real.Gamma b)⁻¹) := by
  have C := (realBesselSeries_deriv b 0).continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
  simpa only [ContinuousWithinAt,realBesselSeries_zero] using C

theorem bessel_exponential_series_connection {ν v : ℝ}
    (hν : ν ∈ Ioo (0:ℝ) 1) (hv : 0 < v) :
    besselExponentialIntegral ν v = Real.pi/Real.sin (Real.pi*ν)*
      (realBesselSeries (1-ν) v-v^ν*realBesselSeries (1+ν) v) := by
  let A := Real.Gamma (1-ν)
  let B := Real.Gamma (1+ν)
  let F (x : ℝ) := A*realBesselSeries (1-ν) x
  let F' (x : ℝ) := A*realBesselSeries (2-ν) x
  let G (x : ℝ) := B*(x^ν*realBesselSeries (1+ν) x)
  let G' (x : ℝ) := B*(x^(ν-1)*realBesselSeries ν x)
  have A₀ : 0 < A := Real.Gamma_pos_of_pos (sub_pos.mpr hν.2)
  have B₁ : B = ν*Real.Gamma ν := by
    unfold B
    rw [add_comm]
    exact Real.Gamma_add_one hν.1.ne'
  have EF : satisfiesBesselEquation ν F F' := by
    intro x hx
    constructor
    · simpa only [F,F',show 1-ν+1 = 2-ν by ring] using
        (realBesselSeries_deriv (1-ν) x).const_mul A
    · have d := (realBesselSeries_deriv (2-ν) x).const_mul A
      convert d using 1
      rw [eq_comm]
      apply (eq_div_iff hx.ne').mpr
      unfold F F'
      have e := realBesselSeries_recurrence (1-ν) x
      rw [show 1-ν+1 = 2-ν by ring,show 1-ν+2 = 2-ν+1 by ring] at e
      linear_combination -A*e
  have EG : satisfiesBesselEquation ν G G' := by
    intro x hx
    constructor
    · have d := ((bessel_rpow_deriv ν hx).mul (realBesselSeries_deriv (1+ν) x)).const_mul B
      change HasDerivAt G _ x at d
      convert d using 1
      unfold G'
      have e := realBesselSeries_recurrence ν x
      rw [add_comm ν 1,add_comm ν 2] at e
      have id : x^ν = x^(ν-1)*x := (bessel_rpow_shift (a := ν) hx).symm
      rw [id,show 1+ν+1 = 2+ν by ring]
      linear_combination B*x^(ν-1)*e
    · have d := ((bessel_rpow_deriv (ν-1) hx).mul (realBesselSeries_deriv ν x)).const_mul B
      change HasDerivAt G' _ x at d
      convert d using 1
      rw [eq_comm]
      apply (eq_div_iff hx.ne').mpr
      unfold G G'
      simp only [Pi.mul_apply,add_comm ν 1]
      have e := bessel_rpow_shift (a := ν-1) hx
      have e' := bessel_rpow_shift (a := ν) hx
      linear_combination (B*(ν-1)*realBesselSeries ν x)*e +
        (B*realBesselSeries (1+ν) x)*e'
  have FL : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have h := (bessel_series_limit (1-ν)).const_mul A
    change Tendsto F (𝓝[>] 0) (𝓝 (A*A⁻¹)) at h
    simpa only [mul_inv_cancel₀ A₀.ne'] using h
  have F'L : Tendsto F' (𝓝[>] 0) (𝓝 (A*(Real.Gamma (2-ν))⁻¹)) :=
    (bessel_series_limit (2-ν)).const_mul A
  have G_zero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have r := (Real.continuousAt_rpow_const 0 ν (Or.inr hν.1.le)).continuousWithinAt (s := Ioi (0:ℝ))
    have e : Tendsto (fun x : ℝ => x^ν) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ContinuousWithinAt,Real.zero_rpow hν.1.ne'] using r
    simpa only [G,zero_mul,mul_zero] using (e.mul (bessel_series_limit (1+ν))).const_mul B
  have G'L : Tendsto (fun x : ℝ => x^(1-ν)*G' x) (𝓝[>] 0) (𝓝 ν) := by
    have e := (bessel_series_limit ν).const_mul B
    have id : B*(Real.Gamma ν)⁻¹ = ν := by
      rw [B₁,mul_assoc,mul_inv_cancel₀ (Real.Gamma_pos_of_pos hν.1).ne',mul_one]
    rw [id] at e
    apply e.congr'
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    unfold G'
    rw [mul_left_comm,← mul_assoc (x^(1-ν)),← Real.rpow_add hx,
      show 1-ν+(ν-1) = 0 by ring,Real.rpow_zero,one_mul]
  have H := bessel_frobenius_connection hν EF EG (besselExponentialIntegral_equation ν)
    (fun x hx => mul_pos A₀ (realBesselSeries_pos (sub_pos.mpr hν.2) hx.le)) FL F'L G_zero G'L
    (besselExponentialIntegral_tendsto_zero hν.1) (besselExponentialSlope_tendsto_zero hν.2) v hv
  let C := Real.pi/Real.sin (Real.pi*ν)
  have refl : A*Real.Gamma ν = C := by
    unfold A C
    rw [mul_comm]
    exact Real.Gamma_mul_Gamma_one_sub ν
  have coeff : (-A/ν)*B = -C := by
    rw [B₁,← mul_assoc,div_mul_cancel₀ _ hν.1.ne',neg_mul,refl]
  rw [H]
  unfold F G
  change Real.Gamma ν*(A*realBesselSeries (1-ν) v)+(-A/ν)*(B*(v^ν*realBesselSeries (1+ν) v)) =
    C*(realBesselSeries (1-ν) v-v^ν*realBesselSeries (1+ν) v)
  rw [← mul_assoc,← mul_assoc,mul_comm (Real.Gamma ν) A,refl,coeff]
  ring

end GLZ.WaveNodes
