module

public import GLZ.SaddleContourEnds
public import GLZ.SaddleRayLocal
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrate the entire Schläfli kernel over the actual saddle branches.
An entire primitive gives the deformation, including its orientation. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set MeasureTheory Filter
open scoped Topology

theorem saddleContourExponential_eq (W β q : ℝ) (z : ℂ) :
    saddleContourExponential W β q z = (Real.exp (-W*q):ℂ)*
      Complex.exp ((q:ℂ)*schlafliAction (Real.cos β) z) := by
  unfold saddleContourExponential saddleParameter
  rw [ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

noncomputable def saddlePairSlope {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (t : ℝ) : ℂ :=
  deriv (saddleRayPoint hW hβ true) t-deriv (saddleRayPoint hW hβ false) t

noncomputable def saddleContourRayDensity {W β : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (q t : ℝ) : ℂ :=
  Complex.exp (I*(q:ℂ)*(saddleValue W β)*((1+t:ℝ):ℂ))*saddlePairSlope hW hβ t

theorem schlafli_eq_saddle_ray {W β q : ℝ} (hW : 0 < W)
    (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (hq : 0 < q)
    (iS : IntegrableOn (saddleContourRayDensity hW hβ q) (Ioi 0)) :
    (Real.exp (-W*q):ℂ)*schlafliContour (Real.cos β) q =
      ∫ t in Ioi (0:ℝ), saddleContourRayDensity hW hβ q t := by
  let F := saddleContourExponential W β q
  let ν := Real.cos β
  let P (v d : ℝ) := (v:ℂ)+(d:ℂ)*I
  let fL (v : ℝ) := F (v:ℂ)
  let fB (d : ℝ) := F (P 0 d)
  let fR (v : ℝ) := F (P v (Real.pi/2))
  let vRight := saddleRayReal hW hβ true
  let vLeft := saddleRayReal hW hβ false
  let zRight := saddleRayPoint hW hβ true
  let zLeft := saddleRayPoint hW hβ false
  let B := (∫ v in Iic (0:ℝ), fL v)+(∫ d in Icc (0:ℝ) (Real.pi/2), fB d)*I+
    ∫ v in Ioi (0:ℝ), fR v
  have ne : 0 < ν := Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos,hβ.1],hβ.2⟩
  have nl : ν < 1 := by
    have e := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show β ∈ Icc 0 Real.pi from ⟨hβ.1.le, by linarith only [hβ.2,Real.pi_pos]⟩) hβ.1
    simpa only [Real.cos_zero] using e
  have df : Differentiable ℂ F := by unfold F saddleContourExponential saddleParameter schlafliAction; fun_prop
  have cf := df.continuous
  obtain ⟨G,d⟩ := df.isExactOn_univ
  have dG (z : ℂ) : HasDerivAt G (F z) z := d z (mem_univ z)
  let H (t : ℝ) := G (zRight t)-G (zLeft t)
  have I_L : IntegrableOn fL (Iic 0) := by
    have L : IntegrableOn (fun v : ℝ => Real.exp (-W*q)*Real.exp ((2*q*(1-ν))*v)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by positivity : 0 < 2*q*(1-ν)) 0).const_mul _
    apply L.mono' (cf.comp continuous_ofReal).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (s := Iic (0:ℝ)) measurableSet_Iic] with v hv
    have k := saddle_original_left_im (W := W) (β := β) hv
    rw [abs_of_nonpos hv] at k
    change ‖saddleContourExponential W β q (v:ℂ)‖ ≤ _
    rw [norm_saddleContourExponential,← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonpos_left k (neg_nonpos.mpr hq.le)]
  have I_R : IntegrableOn fR (Ioi 0) := by
    have rate : -2*q*ν < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hq) ne
    have R : IntegrableOn (fun v : ℝ => Real.exp (-W*q)*Real.exp ((-2*q*ν)*v)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi rate 0).const_mul _
    apply R.mono' (cf.comp (by unfold P; fun_prop)).aestronglyMeasurable
    filter_upwards with v
    change ‖saddleContourExponential W β q ((v:ℂ)+((Real.pi/2:ℝ):ℂ)*I)‖ ≤ _
    rw [norm_saddleContourExponential,saddle_original_right_im,← Real.exp_add,Real.exp_le_exp]
    unfold ν
    ring_nf
    exact le_rfl
  have legL {r : ℝ} (hr : r ≤ 0) : (∫ v in r..0, fL v) = G 0-G (r:ℂ) := by
    have q : uIcc r 0 ⊆ Iic 0 := by rw [uIcc_of_le hr]; exact fun _ hx => hx.2
    simpa only [ofReal_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => (dG (v:ℂ)).comp_ofReal) (I_L.mono_set q).intervalIntegrable
  have legR {r : ℝ} (hr : 0 ≤ r) :
      (∫ v in (0:ℝ)..r, fR v) = G (P r (Real.pi/2))-G (P 0 (Real.pi/2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr (I_R.mono_set Ioc_subset_Ioi_self))
    intro v _
    have E : HasDerivAt (fun v : ℝ => P v (Real.pi/2)) 1 v :=
      Complex.ofRealCLM.hasDerivAt.add_const (((Real.pi/2:ℝ):ℂ)*I)
    simpa only [Function.comp_def,mul_one,fR] using (dG (P v (Real.pi/2))).comp v E
  have legB : (∫ δ in Icc (0:ℝ) (Real.pi/2), fB δ)*I = G (P 0 (Real.pi/2))-G 0 := by
    have cB : Continuous (fun x => fB x*I) :=
      (cf.comp (by unfold P; fun_prop)).mul continuous_const
    have dP (x : ℝ) : HasDerivAt (P 0) I x := by
      have D : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa only [P,ofReal_zero,zero_add,one_mul] using D.mul_const I
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (dG (P 0 x)).comp x (dP x)) (cB.intervalIntegrable (0:ℝ) (Real.pi/2))
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← integral_Icc_eq_integral_Ioc] at e
    simpa only [Function.comp_apply,P,ofReal_zero,zero_mul,zero_add,fB] using e
  have L := intervalIntegral_tendsto_integral_Iic 0 I_L (saddleRayReal_tendsto_left hW hβ)
  have R := intervalIntegral_tendsto_integral_Ioi 0 I_R (saddleRayReal_tendsto_right hW hβ)
  have lim : Tendsto H atTop (𝓝 B) := by
    let rightConnector := saddleVerticalConnector hW hβ true q
    let leftConnector := saddleVerticalConnector hW hβ false q
    have rightLimit := saddleVerticalConnector_tendsto hW hβ hq true
    have leftLimit := saddleVerticalConnector_tendsto hW hβ hq false
    let mid := (∫ δ in Icc (0:ℝ) (Real.pi/2), fB δ)*I
    have M : Tendsto (fun _ : ℝ => mid) atTop (𝓝 mid) := tendsto_const_nhds
    have X := (((L.add M).add R).add rightLimit).sub leftLimit
    have T : Tendsto (fun t : ℝ => (∫ v in vLeft t..0, fL v)+
        (∫ δ in Icc (0:ℝ) (Real.pi/2), fB δ)*I+(∫ v in (0:ℝ)..vRight t, fR v)+rightConnector t-leftConnector t)
        atTop (𝓝 B) := by simpa only [B,mid,add_zero,sub_zero] using X
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have p : 0 < vRight t := (saddleRayReal_spec hW hβ true ht).1
    have n : vLeft t < 0 := (saddleRayReal_spec hW hβ false ht).1
    have j (s : Bool) := saddleVerticalConnector_primitive hW hβ s q t dG
    have a : rightConnector t = G (zRight t)-G (P (vRight t) (Real.pi/2)) := j true
    have b : leftConnector t = G (zLeft t)-G (vLeft t:ℂ) := by
      simpa only [saddleEndAngle,Bool.false_eq_true,if_false,ofReal_zero,zero_mul,add_zero] using j false
    rw [legL n.le,legR p.le,legB,a,b]
    unfold H
    ring
  have cH : ContinuousWithinAt H (Ici 0) 0 := by
    have dg : Differentiable ℂ G := fun x => (dG x).differentiableAt
    have C := dg.continuous
    exact ((C.continuousAt.comp (saddleRayPoint_continuousAt_zero hW hβ true)).sub
      (C.continuousAt.comp (saddleRayPoint_continuousAt_zero hW hβ false))).continuousWithinAt
  have H₀ : H 0 = 0 := by
    have e (r : Bool) : saddleRayPoint hW hβ r 0 = (β:ℂ)*I := by
      simp [saddleRayPoint,saddleRayReal_of_nonpos hW hβ r le_rfl,saddleGraphPoint,saddleGraphAngle]
    simp only [H,zRight,zLeft,e,sub_self]
  have hD (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt H (saddleContourRayDensity hW hβ q t) t := by
    have a := (saddleRayPoint_deriv hW hβ true ht).differentiableAt.hasDerivAt
    have b := (saddleRayPoint_deriv hW hβ false ht).differentiableAt.hasDerivAt
    have D := ((dG (zRight t)).comp t a).sub ((dG (zLeft t)).comp t b)
    change HasDerivAt H (F (zRight t)*deriv zRight t-F (zLeft t)*deriv zLeft t) t at D
    convert D using 1
    unfold saddleContourRayDensity F saddleContourExponential saddlePairSlope zRight zLeft
    rw [saddleRayPoint_exact hW hβ true ht,saddleRayPoint_exact hW hβ false ht,← mul_assoc,mul_sub]
  have ray := integral_Ioi_of_hasDerivAt_of_tendsto cH hD iS lim
  rw [H₀,sub_zero] at ray
  rw [ray]
  unfold B fL fB fR F schlafliContour
  simp only [saddleContourExponential_eq,P,ofReal_zero,zero_add,integral_const_mul]
  ring

end GLZ.PositivePhase
