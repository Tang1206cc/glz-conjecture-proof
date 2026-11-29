module

public import GLZ.BarnesClock
public import GLZ.BarnesPeriodic
public import GLZ.BesselConnection
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The negative-argument branch and a rescaled slow branch have a
common Bessel argument. Their difference is the Barnes integral. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet

local notation "Q" => Complex.regularizedHGFun

noncomputable def barnesRawWave (a Y : ℝ) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)*((Y:ℂ)*s)^(2*s)*(Gamma (1+(a:ℂ)*s)/Gamma (1+s))*
    Q 0 {1+(1+(a:ℂ))*s} (((Y:ℂ)*s)^2)/Complex.sin ((Real.pi:ℂ)*s)

theorem sin_pi_mul_ne_of_im {s : ℂ} (hs : s.im ≠ 0) :
    Complex.sin ((Real.pi:ℂ)*s) ≠ 0 := by
  unfold Complex.sin
  refine div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_) I_ne_zero) (by norm_num)
  intro e
  have h := congrArg norm e
  rw [norm_exp,norm_exp] at h
  have h := Real.exp_injective h
  simp only [mul_re,mul_im,neg_re,neg_im,ofReal_re,ofReal_im,I_re,I_im,mul_zero,one_mul,
    mul_one,zero_mul,sub_zero,zero_add,zero_sub,neg_neg] at h
  have e := mul_ne_zero Real.pi_ne_zero hs
  exact e (by linarith only [h])

theorem gamma_one_add_ne_of_im {s : ℂ} (hs : s.im ≠ 0) : Gamma (1+s) ≠ 0 := by
  apply Gamma_ne_zero
  intro n e
  have z := congrArg Complex.im e
  simp only [add_im,one_im,zero_add,neg_im,natCast_im,neg_zero] at z
  exact hs z

private theorem barnesRawWave_reflect (a Y : ℝ) {s : ℂ} (hs : s.im ≠ 0) :
    barnesRawWave a Y s =
      -((Y:ℂ)*s)^(2*s)*Gamma (-s)*Gamma (1+(a:ℂ)*s)*
        Q 0 {1+(1+(a:ℂ))*s} (((Y:ℂ)*s)^2) := by
  have sn := sin_pi_mul_ne_of_im hs
  have gn := gamma_one_add_ne_of_im hs
  have f := Gamma_mul_Gamma_one_sub (-s)
  rw [sub_neg_eq_add,mul_neg,Complex.sin_neg,div_neg] at f
  have e : Gamma (-s)*Gamma (1+s)*Complex.sin ((Real.pi:ℂ)*s) = -(Real.pi:ℂ) :=
    (eq_div_iff sn).mp (f.trans (neg_div _ _).symm)
  let P := ((Y:ℂ)*s)^(2*s)
  let H := Gamma (1+(a:ℂ)*s)
  let G := Q 0 {1+(1+(a:ℂ))*s} (((Y:ℂ)*s)^2)
  have E : (Real.pi:ℂ)/(Gamma (1+s)*Complex.sin ((Real.pi:ℂ)*s)) = -Gamma (-s) := by
    apply (div_eq_iff (mul_ne_zero gn sn)).mpr
    linear_combination e
  change (Real.pi:ℂ)*P*(H/Gamma (1+s))*G/Complex.sin ((Real.pi:ℂ)*s) = -P*Gamma (-s)*H*G
  calc
    _ = P*H*G*((Real.pi:ℂ)/(Gamma (1+s)*Complex.sin ((Real.pi:ℂ)*s))) := by
      field_simp [sn,gn] <;> ring
    _ = _ := by rw [E]; ring

private theorem log_neg_on_upper {v : ℂ} (h : 0 < v.im) :
    Complex.log (-v) = Complex.log v-(Real.pi:ℂ)*I := by
  apply Complex.ext
  · simp only [Complex.log_re,norm_neg,sub_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero]
  · simp only [Complex.log_im,arg_neg_eq_arg_sub_pi_of_im_pos h,sub_im,mul_im,ofReal_re,ofReal_im,
      I_re,I_im,mul_one,mul_zero,add_zero]

private theorem barnesFast_branch (a : ℝ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : 0 < w.im) :
    let V := (Y:ℂ)*w
    let ν := (1+(a:ℂ))*w
    let H := V^(((a-1:ℝ):ℂ)*w)*Gamma w*Gamma (1-(a:ℂ)*w)
    barnesRawWave a Y (-w) =
      -Complex.exp (barnesPeriodicPhase 1 w)*H*(V^(-ν)*Q 0 {1-ν} (V^2)) := by
  let V := (Y:ℂ)*w
  let ν := (1+(a:ℂ))*w
  let p : ℂ := ((a-1:ℝ):ℂ)*w
  have vp : 0 < V.im := by
    simpa only [V,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_pos hY hw
  have vn : V ≠ 0 := fun h => vp.ne' (by rw [h,zero_im])
  have wn : (-w).im ≠ 0 := by rw [neg_im]; exact neg_ne_zero.mpr hw.ne'
  have E : (-V)^(2*(-w)) = Complex.exp (barnesPeriodicPhase 1 w)*(V^p*V^(-ν)) := by
    rw [← Complex.cpow_add p (-ν) vn,Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr vn),
      log_neg_on_upper vp,Complex.cpow_def_of_ne_zero vn,← Complex.exp_add]
    congr 1
    unfold p ν barnesPeriodicPhase
    push_cast
    ring
  rw [barnesRawWave_reflect a Y wn,mul_neg,neg_neg,neg_sq]
  change -(-V)^(2*(-w))*Gamma w*Gamma (1+(a:ℂ)*(-w))*Q 0 {1+(1+(a:ℂ))*(-w)} (V^2) = _
  rw [show 1+(a:ℂ)*(-w) = 1-(a:ℂ)*w by ring,
    show 1+(1+(a:ℂ))*(-w) = 1-ν by unfold ν; ring,E]
  ring

private theorem barnesSlow_branch {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {w : ℂ} (hw : 0 < w.im) :
    let V := (Y:ℂ)*w
    let ν := (1+(a:ℂ))*w
    let H := V^(((a-1:ℝ):ℂ)*w)*Gamma w*Gamma (1-(a:ℂ)*w)
    (a:ℂ)*barnesRawWave a⁻¹ (Y/a) ((a:ℂ)*w) = H*(V^ν*Q 0 {1+ν} (V^2)) := by
  let V := (Y:ℂ)*w
  let ν := (1+(a:ℂ))*w
  let p : ℂ := ((a-1:ℝ):ℂ)*w
  have an : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have wn : w ≠ 0 := fun h => hw.ne' (by rw [h,zero_im])
  have vn : V ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hY.ne') wn
  have aw : ((a:ℂ)*w).im ≠ 0 := by
    simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero ha.ne' hw.ne'
  have A : ((Y/a:ℝ):ℂ)*((a:ℂ)*w) = V := by rw [ofReal_div,← mul_assoc,div_mul_cancel₀ _ an]
  have B : (↑(a⁻¹):ℂ)*((a:ℂ)*w) = w := by rw [ofReal_inv,← mul_assoc,inv_mul_cancel₀ an,one_mul]
  have C : (1+(↑(a⁻¹):ℂ))*((a:ℂ)*w) = ν := by
    rw [add_mul,one_mul,B]
    unfold ν
    ring
  have D₀ := Gamma_add_one (-((a:ℂ)*w)) (neg_ne_zero.mpr (mul_ne_zero an wn))
  have D : Gamma (1-(a:ℂ)*w) = -((a:ℂ)*w)*Gamma (-((a:ℂ)*w)) := by
    rw [sub_eq_add_neg,add_comm 1]
    exact D₀
  have E := Gamma_add_one w wn
  rw [add_comm] at E
  rw [barnesRawWave_reflect _ _ aw,A,B,C,E,D,show 2*((a:ℂ)*w) = p+ν by unfold p ν; push_cast; ring]
  rw [Complex.cpow_add p ν vn]
  ring

theorem barnes_bessel_split {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y) {w : ℂ}
    (hr : 0 < w.re) (hi : 0 < w.im) :
    let V := (Y:ℂ)*w
    let ν := (1+(a:ℂ))*w
    let H := V^(((a-1:ℝ):ℂ)*w)*Gamma w*Gamma (1-(a:ℂ)*w)
    barnesRawWave a Y (-w)+Complex.exp (barnesPeriodicPhase 1 w)*(a:ℂ)*
      barnesRawWave a⁻¹ (Y/a) ((a:ℂ)*w) =
      -Complex.exp (barnesPeriodicPhase 1 w)*H*
        (Complex.sin ((Real.pi:ℂ)*ν)*besselCoshIntegral ν (2*V)/(Real.pi:ℂ)) := by
  let V := (Y:ℂ)*w
  let ν := (1+(a:ℂ))*w
  let H := V^(((a-1:ℝ):ℂ)*w)*Gamma w*Gamma (1-(a:ℂ)*w)
  have hV : 0 < (2*V).re := by
    rw [show (2:ℂ)*V = ((2*Y:ℝ):ℂ)*w by unfold V; push_cast; ring]
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using
      mul_pos (show 0 < 2*Y by positivity) hr
  have e := bessel_connection ν hV
  have A : 2*V/2 = V := by ring
  rw [besselConnectionRhs,A] at e
  have F := barnesFast_branch a hY hi
  have S := barnesSlow_branch ha hY hi
  change barnesRawWave a Y (-w) = -Complex.exp (barnesPeriodicPhase 1 w)*H*
    (V^(-ν)*Q 0 {1-ν} (V^2)) at F
  change (a:ℂ)*barnesRawWave a⁻¹ (Y/a) ((a:ℂ)*w) = H*(V^ν*Q 0 {1+ν} (V^2)) at S
  change barnesRawWave a Y (-w)+Complex.exp (barnesPeriodicPhase 1 w)*(a:ℂ)*
    barnesRawWave a⁻¹ (Y/a) ((a:ℂ)*w) = _
  rw [mul_assoc,S,F,e]
  generalize V^(-ν)*Q 0 {1-ν} (V^2) = U
  generalize V^ν*Q 0 {1+ν} (V^2) = T
  unfold H V at *
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end GLZ.WaveNodes
