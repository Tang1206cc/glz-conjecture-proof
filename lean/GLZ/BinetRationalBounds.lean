module

public import GLZ.BinetRationalDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Explicit integrals of the cubic rational kernel give uniform Binet
derivative bounds that also hold to the left of the imaginary axis. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set Filter MeasureTheory
open scoped Topology

theorem cubicDistance_integrals {z : ℂ} (hz : 0 < z.im) :
    (IntegrableOn (fun x : ℝ => (‖z+(x:ℂ)‖^3)⁻¹) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), (‖z+(x:ℂ)‖^3)⁻¹) = 1/(‖z‖*(‖z‖+z.re))) ∧
    (IntegrableOn (fun x : ℝ => x/‖z+(x:ℂ)‖^3) (Ioi 0) ∧
      (∫ x in Ioi (0:ℝ), x/‖z+(x:ℂ)‖^3) = 1/(‖z‖+z.re)) := by
  let r := z.re
  let y := z.im
  let u (x : ℝ) := r+x
  let q (x : ℝ) := Real.sqrt (u x^2+y^2)
  let F (x : ℝ) := (u x/q x)/y^2
  let G (x : ℝ) := -(q x)⁻¹-r*F x
  have yp : 0 < y := hz
  have nq (x : ℝ) : ‖z+(x:ℂ)‖ = q x := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [u,q,r,y,add_re,add_im,ofReal_re,ofReal_im,add_zero,pow_two]
  have qp (x : ℝ) : 0 < q x := Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_pos yp,sq_nonneg (u x)])
  have q₂ (x : ℝ) : q x^2 = u x^2+y^2 := Real.sq_sqrt (by positivity)
  have du (x : ℝ) : HasDerivAt u 1 x := (hasDerivAt_id x).const_add r
  have dq (x : ℝ) : HasDerivAt q (u x/q x) x := by
    have a := ((du x).pow 2).add_const (y^2)
    have b : u x^2+y^2 ≠ 0 := by nlinarith only [sq_pos_of_pos yp,sq_nonneg (u x)]
    have c := (Real.hasDerivAt_sqrt b).comp x a
    change HasDerivAt q (1/(2*q x)*(2*u x^(2-1:ℕ)*1)) x at c
    convert c using 1
    norm_num
    field_simp [(qp x).ne'] <;> ring
  have dF (x : ℝ) : HasDerivAt F ((q x^3)⁻¹) x := by
    have H := (((du x).div (dq x) (qp x).ne').div_const (y^2))
    change HasDerivAt F ((1*q x-u x*(u x/q x))/q x^2/y^2) x at H
    convert H using 1
    field_simp [(qp x).ne',yp.ne']
    linear_combination -q₂ x
  have dG (x : ℝ) : HasDerivAt G (x/q x^3) x := by
    have H := (((dq x).inv (qp x).ne').neg).sub ((dF x).const_mul r)
    change HasDerivAt G (-(-(u x/q x)/q x^2)-r*(q x^3)⁻¹) x at H
    convert H using 1
    unfold u
    field_simp [(qp x).ne'] <;> ring
  have uLim : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop r tendsto_id
  have u_le_q (x : ℝ) : u x ≤ q x := by
    rw [← nq]
    simpa only [u,r,add_re,ofReal_re] using re_le_norm (z+(x:ℂ))
  have qLim : Tendsto q atTop atTop := tendsto_atTop_mono u_le_q uLim
  have iLim : Tendsto (fun x => (q x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp qLim
  have L : Tendsto (fun x => u x/q x) atTop (𝓝 1) := by
    have l : Tendsto (fun x => 1-y*(q x)⁻¹) atTop (𝓝 1) := by
      simpa only [mul_zero,sub_zero] using (iLim.const_mul y).const_sub (1:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds
    · filter_upwards [uLim.eventually_ge_atTop (0:ℝ)] with x ux
      have Q : q x ≤ u x+y := by
        apply (sq_le_sq₀ (qp x).le (add_nonneg ux yp.le)).mp
        rw [q₂]
        nlinarith only [mul_nonneg ux yp.le]
      rw [← div_eq_mul_inv,show 1-y/q x = (q x-y)/q x by
        field_simp [(qp x).ne'] <;> ring]
      exact div_le_div_of_nonneg_right (by linarith only [Q]) (qp x).le
    · exact Eventually.of_forall (fun x => (div_le_one (qp x)).mpr (u_le_q x))
  have LF : Tendsto F atTop (𝓝 (1/y^2)) := L.div_const _
  have LG : Tendsto G atTop (𝓝 (-r*(1/y^2))) := by
    simpa only [G,neg_zero,zero_sub,neg_mul] using iLim.neg.sub (LF.const_mul r)
  have fN (x : ℝ) (_ : x ∈ Ioi 0) : 0 ≤ (q x^3)⁻¹ := by positivity [qp x]
  have gN (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ x/q x^3 := div_nonneg hx.le (pow_nonneg (qp x).le _)
  have fI := integrableOn_Ioi_deriv_of_nonneg' (fun x (_ : x ∈ Ici (0:ℝ)) => dF x) fN LF
  have gI := integrableOn_Ioi_deriv_of_nonneg' (fun x (_ : x ∈ Ici (0:ℝ)) => dG x) gN LG
  have fE := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x (_ : x ∈ Ici (0:ℝ)) => dF x) fN LF
  have gE := integral_Ioi_of_hasDerivAt_of_nonneg' (fun x (_ : x ∈ Ici (0:ℝ)) => dG x) gN LG
  have U : u 0 = r := by simp [u]
  have Z : q 0 = ‖z‖ := by simpa only [ofReal_zero,add_zero] using (nq 0).symm
  have Q := q₂ 0
  rw [U,Z] at Q
  have zp : 0 < ‖z‖ := Z ▸ qp 0
  have rr : 0 < ‖z‖+r := by
    have v := (abs_re_le_norm z)
    have e : -r ≠ ‖z‖ := by
      intro h
      rw [← h,neg_sq] at Q
      linarith only [Q,sq_pos_of_pos yp]
    linarith only [lt_of_le_of_ne ((neg_le_abs r).trans v) e]
  have E : 1/y^2-F 0 = 1/(‖z‖*(‖z‖+r)) := by
    unfold F
    rw [U,Z]
    field_simp [yp.ne',zp.ne',rr.ne']
    nlinarith only [Q]
  have H : -r*(1/y^2)-G 0 = 1/(‖z‖+r) := by
    have rel : G 0 = -‖z‖⁻¹-r*F 0 := by unfold G; rw [Z]
    rw [rel,show -r*(1/y^2)-(-‖z‖⁻¹-r*F 0) = ‖z‖⁻¹-r*(1/y^2-F 0) by ring,E]
    field_simp [zp.ne',rr.ne'] <;> ring
  simp_rw [nq]
  exact ⟨⟨fI,fE.trans E⟩,⟨gI,gE.trans H⟩⟩

theorem norm_rationalBinet_deriv_le {z : ℂ} (hz : 0 < z.im) :
    ‖deriv rationalBinet z‖ ≤ 1/(4*‖z‖*(‖z‖+z.re)) ∧
      ‖deriv rationalBinet z‖ ≤ 1/(‖z‖+z.re) := by
  obtain ⟨⟨i,F⟩,⟨j,G⟩⟩ := cubicDistance_integrals hz
  let H (x : ℝ) := (-2:ℂ)*((periodicWeight x:ℂ)/(z+(x:ℂ))^3)
  have B : deriv rationalBinet z = ∫ x in Ioi (0:ℝ), H x := by
    rw [(rationalBinet_deriv hz).deriv]
    unfold H
    rw [integral_const_mul]
  have N (x : ℝ) : ‖H x‖ = 2*periodicWeight x/‖z+(x:ℂ)‖^3 := by
    unfold H
    rw [norm_mul,norm_neg,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,norm_div,norm_pow,norm_real,
      Real.norm_of_nonneg (periodicWeight_bounds x).1,mul_div_assoc]
  rw [B]
  constructor
  · have S : ‖∫ x in Ioi (0:ℝ), H x‖ ≤
        ∫ x in Ioi (0:ℝ), (1/4:ℝ)*(‖z+(x:ℂ)‖^3)⁻¹ := by
      apply norm_integral_le_of_norm_le (i.const_mul _)
      filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x _
      rw [N,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith only [(periodicWeight_bounds x).2]) (by positivity)
    have E : (∫ x in Ioi (0:ℝ), (1/4:ℝ)*(‖z+(x:ℂ)‖^3)⁻¹) =
        1/(4*‖z‖*(‖z‖+z.re)) := by
      rw [integral_const_mul,F,show 4*‖z‖*(‖z‖+z.re) = 4*(‖z‖*(‖z‖+z.re)) by ring,
        one_div_mul_one_div]
    exact S.trans_eq E
  · apply (norm_integral_le_of_norm_le j ?_).trans_eq G
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x hx
    rw [N]
    exact div_le_div_of_nonneg_right (two_mul_periodicWeight_le hx.le) (by positivity)

theorem norm_rationalBinet_deriv_sector {z : ℂ} (hz : 0 < z.im)
    (hr : -(42/100)*‖z‖ ≤ z.re) :
    ‖deriv rationalBinet z‖ ≤ (44/100)/‖z‖^2 ∧ ‖z*deriv rationalBinet z‖ ≤ 2 := by
  have Z : 0 < ‖z‖ := hz.trans_le (im_le_norm z)
  have r : (58/100)*‖z‖ ≤ ‖z‖+z.re := by linarith only [hr]
  have p : 0 < ‖z‖+z.re := (mul_pos (by norm_num) Z).trans_le r
  obtain ⟨b,c⟩ := norm_rationalBinet_deriv_le hz
  constructor
  · apply b.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have m := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (44/100)*4*‖z‖)
    nlinarith only [m,sq_nonneg ‖z‖]
  · rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left c Z.le).trans
    rw [mul_one_div]
    apply (div_le_iff₀ p).mpr
    linarith only [r,Z]

end GLZ.Binet
