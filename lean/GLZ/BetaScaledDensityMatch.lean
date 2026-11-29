module

public import GLZ.BetaScaledDensity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The derivative of the exact scaled fiber identity identifies its
Jacobian with the two contributions to the continued Beta density. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Metric Filter Set
open scoped Topology Asymptotics

private noncomputable def betaScaledWeight0 (g : ℝ) : ℂ :=
  Complex.exp ((Real.log (1-(betaStationary g)^2):ℂ)/2)

noncomputable def betaScaledDensityLeading (g : ℝ) : ℝ :=
  (1-betaStationary g)/(Real.sqrt (betaScaledLeading (betaLocalGamma g))*
    Real.sqrt (1-(betaStationary g)^2))

private theorem betaScaledWeight0_eq (g : ℝ) : betaScaledWeight0 g = (Real.sqrt (1-(betaStationary g)^2):ℂ) := by
  have p := (betaStationary_spec g).1
  rw [betaScaledWeight0,show (Real.log (1-(betaStationary g)^2):ℂ)/2 =
    ((Real.log (1-(betaStationary g)^2)/2:ℝ):ℂ) by push_cast; ring,← ofReal_exp,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos p]
  congr 1 <;> ring

private theorem betaScaledBranch_jacobian {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {w : ℂ} (hw : ‖w‖ < 3/5) :
    let γ := betaLocalGamma g
    let A : ℂ := betaScaledLeading γ
    let U := betaScaledInverse γ
    let x := betaScaledPoint g (U w)
    let z : ℂ := betaStationary g
    ((1-betaStationary g:ℝ):ℂ)*deriv U w*((x-z)*(2+(g:ℂ)*(x+z))) =
      2*A*w*(1-x^2) := by
  let γ := betaLocalGamma g
  let A : ℂ := betaScaledLeading γ
  let L : ℂ := (1-betaStationary g:ℝ)
  let U := betaScaledInverse γ
  let x (p : ℂ) := betaScaledPoint g (U p)
  let z : ℂ := betaStationary g
  let y (p : ℂ) := betaSectorTarget g (A*p^2)
  have gγ := betaLocalGamma_unit hg
  have b : HasDerivAt x (L*deriv U w) w :=
    ((betaScaledInverse_deriv gγ hw).differentiableAt.hasDerivAt.const_mul L).const_add z
  have d := (betaSectorFun_deriv g (x w)).comp w b
  have c : HasDerivAt y (Complex.exp ((betaPeak g:ℂ)-A*w^2)*(-(2*A*w))) w := by
    have e := ((((hasDerivAt_id w).pow 2).const_mul A).const_sub (betaPeak g:ℂ)).cexp
    change HasDerivAt y _ w at e
    convert e using 1
    norm_num only [Pi.pow_apply,id_eq,Nat.cast_ofNat,show (2-1:ℕ) = 1 by decide,pow_one,mul_one]
    ring
  have eq (p : ℂ) (hp : ‖p‖ < 3/5) : betaSectorFun g (x p) = y p := by
    have I := betaScaledInverse_spec gγ hp.le
    unfold x y
    rw [betaScaledPoint_equation hg (I.1.trans (by norm_num)),betaScaledInverse_time gγ hp.le]
  have E : (betaSectorFun g ∘ x) =ᶠ[𝓝 w] y := by
    have wp : w ∈ ball (0:ℂ) (3/5) := by simpa only [mem_ball,dist_zero_right] using hw
    filter_upwards [isOpen_ball.mem_nhds wp] with p hp
    exact eq p (by simpa only [mem_ball,dist_zero_right] using hp)
  have H := d.deriv.symm.trans (c.congr_of_eventuallyEq E).deriv
  have f : Complex.exp ((betaPeak g:ℂ)-A*w^2) = Complex.exp ((g:ℂ)*x w)*(1-(x w)^2) :=
    (eq w hw).symm
  rw [f] at H
  have k : (g:ℂ)*(1-(x w)^2)-2*x w = -(x w-z)*(2+(g:ℂ)*(x w+z)) := by
    have h := congrArg Complex.ofReal (betaStationary_spec g).2.1
    push_cast at h
    unfold z
    linear_combination h
  rw [k] at H
  change L*deriv U w*((x w-z)*(2+(g:ℂ)*(x w+z))) = 2*A*w*(1-(x w)^2)
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((g:ℂ)*x w))
  linear_combination -H

private theorem betaScaledBranch_match {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {w : ℂ}
    (hw : ‖w‖ < 3/5) {t : ℂ} {right : Bool} (ht : t ∈ betaTimeSector)
    (e : t = (betaScaledLeading (betaLocalGamma g):ℂ)*w^2)
    (hs : let u := betaScaledInverse (betaLocalGamma g) w; if right then 0 < u.re else u.re < 0) :
    w*betaSectorBranchDensity g right t =
      ((1-betaStationary g:ℝ):ℂ)/(2*(betaScaledLeading (betaLocalGamma g):ℂ)*betaScaledWeight0 g)*
        betaScaledDensityBranch (betaLocalGamma g) w := by
  let γ := betaLocalGamma g
  let A : ℂ := betaScaledLeading γ
  let L : ℂ := (1-betaStationary g:ℝ)
  let U := betaScaledInverse γ
  let u := U w
  let x := betaScaledPoint g u
  let z : ℂ := betaStationary g
  let Q := (x-z)*(2+(g:ℂ)*(x+z))
  let K := betaSectorWeight g t x
  let C := betaScaledWeight0 g
  let V := Complex.exp ((A*w^2+((1-γ:ℝ):ℂ)*u)/2)
  have p : 0 < 1-betaStationary g := by linarith only [(betaStationary_le_five_twelfths hg).2]
  have I := betaScaledInverse_spec (betaLocalGamma_unit hg) hw.le
  have hEq : betaSectorFun g x = betaSectorTarget g t := by
    unfold x
    rw [betaScaledPoint_equation hg (I.1.trans (by norm_num)),betaScaledInverse_time (betaLocalGamma_unit hg) hw.le,← e]
  have xp : x.re = betaStationary g+(1-betaStationary g)*u.re := by
    simp only [x,betaScaledPoint,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have hside : if right then betaStationary g < x.re else x.re < betaStationary g := by
    cases right
    · change u.re < 0 at hs
      change x.re < betaStationary g
      rw [xp]
      linarith only [mul_neg_of_pos_of_neg p hs]
    · change 0 < u.re at hs
      change betaStationary g < x.re
      rw [xp]
      linarith only [mul_pos p hs]
  have Z := betaSectorInverse_eq_of_solution hg ht right
    (betaScaledPoint_norm_lt_two hg (I.1.trans (by norm_num))) hside hEq
  have J := betaScaledBranch_jacobian hg hw
  change L*deriv U w*Q = 2*A*w*(1-x^2) at J
  have E : K^2 = 1-x^2 := betaSectorWeight_sq hEq
  rw [← E] at J
  have Kn : K ≠ 0 := Complex.exp_ne_zero _
  have An : A ≠ 0 := ofReal_ne_zero.mpr (betaScaledLeading_pos γ).ne'
  have wn : w ≠ 0 := by
    intro h
    rw [h,pow_two,mul_zero,mul_zero] at e
    exact (show 0 < t.re from ht.1).ne' (by rw [e,zero_re])
  have Qn : Q ≠ 0 := by
    intro h
    rw [h,mul_zero] at J
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) An) wn) (pow_ne_zero _ Kn)) J.symm
  have s : K*V = C := by
    unfold K V C betaSectorWeight betaScaledWeight0
    rw [← Complex.exp_add]
    congr 1
    have E₀ := congrArg Complex.ofReal (betaStationary_spec g).2.2
    have E₁ := congrArg Complex.ofReal (betaLocalGamma_linear hg)
    push_cast at E₀ E₁
    rw [show t = A*w^2 from e]
    unfold x betaScaledPoint
    push_cast
    linear_combination E₀/2-E₁*u/2
  have v := congrArg (fun y : ℂ => y*V) J
  rw [pow_two,mul_assoc (2*A*w) (K*K) V,show K*K*V = K*C by rw [mul_assoc,s]] at v
  unfold betaSectorBranchDensity
  rw [Z]
  change w*(K/Q) = (L/(2*A*C))*(deriv U w*V)
  have Cn : C ≠ 0 := Complex.exp_ne_zero _
  field_simp [Qn,An,Cn]
  linear_combination -v

noncomputable def betaScaledTimeRoot (g : ℝ) (t : ℂ) : ℂ :=
  (t/(betaScaledLeading (betaLocalGamma g):ℂ))^(1/2:ℂ)

theorem betaScaledTimeRoot_sq (g : ℝ) (t : ℂ) :
    betaScaledTimeRoot g t ^ 2 = t/(betaScaledLeading (betaLocalGamma g):ℂ) := by
  rw [betaScaledTimeRoot,← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]

theorem betaScaledTimeRoot_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ} (ht : ‖t‖ < 21/100) :
    ‖betaScaledTimeRoot g t‖ < 3/5 := by
  let A := betaScaledLeading (betaLocalGamma g)
  have Ap : 0 < A := betaScaledLeading_pos _
  have b : ‖betaScaledTimeRoot g t‖^2 < (3/5:ℝ)^2 := by
    rw [← norm_pow,betaScaledTimeRoot_sq,norm_div,norm_real,Real.norm_of_nonneg Ap.le]
    exact (div_lt_iff₀ Ap).mpr (ht.trans (betaLocalGamma_leading_lower hg))
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp b

private theorem betaScaledTimeRoot_analytic {g : ℝ} {t : ℂ} (ht : t ∈ betaTimeSector) :
    AnalyticAt ℂ (betaScaledTimeRoot g) t := by
  let A := betaScaledLeading (betaLocalGamma g)
  have Ap : 0 < A := betaScaledLeading_pos _
  have p : 0 < (t/(A:ℂ)).re := by
    rw [div_eq_mul_inv,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_pos ht.1 (inv_pos.mpr Ap)
  exact (analyticAt_id.div analyticAt_const (ofReal_ne_zero.mpr Ap.ne')).cpow analyticAt_const
    (mem_slitPlane_iff.mpr (Or.inl p))

private theorem betaScaledTimeRoot_ofReal (g : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    betaScaledTimeRoot g (t:ℂ) = (Real.sqrt (t/betaScaledLeading (betaLocalGamma g)):ℂ) := by
  let A := betaScaledLeading (betaLocalGamma g)
  unfold betaScaledTimeRoot
  rw [← ofReal_div,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,
    ← ofReal_cpow (div_nonneg ht (betaScaledLeading_pos (betaLocalGamma g)).le),← Real.sqrt_eq_rpow]

private theorem betaScaledPair_match {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ}
    (ht : t ∈ betaTimeSector) (hn : ‖t‖ < 21/100)
    (positive : 0 < (betaScaledInverse (betaLocalGamma g) (betaScaledTimeRoot g t)).re)
    (negative : (betaScaledInverse (betaLocalGamma g) (-betaScaledTimeRoot g t)).re < 0) :
    ((Real.sqrt (betaScaledLeading (betaLocalGamma g)):ℂ)*betaScaledTimeRoot g t)*betaSectorDensity g t =
      (betaScaledDensityLeading g:ℂ)*betaScaledDensityPair (betaLocalGamma g) (betaScaledTimeRoot g t) := by
  let γ := betaLocalGamma g
  let A := betaScaledLeading γ
  let w := betaScaledTimeRoot g t
  let S : ℂ := Real.sqrt A
  let C := betaScaledWeight0 g
  let L : ℂ := (1-betaStationary g:ℝ)
  have a := betaScaledLeading_pos γ
  have an : (A:ℂ) ≠ 0 := ofReal_ne_zero.mpr a.ne'
  have sn : S ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr a).ne'
  have cn : C ≠ 0 := Complex.exp_ne_zero _
  have s₂ : S^2 = (A:ℂ) := by unfold S; rw [← ofReal_pow,Real.sq_sqrt a.le]
  have wp : ‖w‖ < 3/5 := betaScaledTimeRoot_bound hg hn
  have wn : ‖-w‖ < 3/5 := by simpa only [norm_neg] using wp
  have eq : t = (A:ℂ)*w^2 := by
    rw [show w^2 = t/(A:ℂ) from betaScaledTimeRoot_sq g t,mul_div_cancel₀ _ an]
  have ep : t = (A:ℂ)*(-w)^2 := by rw [neg_sq,← eq]
  have P := betaScaledBranch_match hg wp (right := true) ht eq positive
  have N := betaScaledBranch_match hg wn (right := false) ht ep negative
  have H : w*(betaSectorDensity g t) =
      (L/(2*(A:ℂ)*C))*(betaScaledDensityBranch γ w+betaScaledDensityBranch γ (-w)) := by
    unfold betaSectorDensity
    change w*betaSectorBranchDensity g true t = _ at P
    change (-w)*betaSectorBranchDensity g false t = _ at N
    linear_combination P+N
  have Z : (betaScaledDensityLeading g:ℂ) = L/(S*C) := by
    unfold betaScaledDensityLeading L S A γ
    rw [ofReal_div,ofReal_mul,show C = _ from betaScaledWeight0_eq g]
  change (S*w)*betaSectorDensity g t = _
  rw [mul_assoc,H,Z,betaScaledDensityPair]
  rw [← s₂]
  field_simp [sn,cn] <;> ring

theorem betaSectorDensity_times_scaledRoot {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ}
    (ht : t ∈ betaTimeSector) (hn : ‖t‖ < 21/100) :
    ((Real.sqrt (betaScaledLeading (betaLocalGamma g)):ℂ)*betaScaledTimeRoot g t)*betaSectorDensity g t =
      (betaScaledDensityLeading g:ℂ)*betaScaledDensityPair (betaLocalGamma g) (betaScaledTimeRoot g t) := by
  let γ := betaLocalGamma g
  let A := betaScaledLeading γ
  let U := betaScaledInverse γ
  let W := betaScaledTimeRoot g
  let D := betaTimeSector ∩ ball (0:ℂ) (21/100)
  let F (t : ℂ) := ((Real.sqrt A:ℂ)*W t)*betaSectorDensity g t
  let H (t : ℂ) := (betaScaledDensityLeading g:ℂ)*betaScaledDensityPair γ (W t)
  have G := betaLocalGamma_unit hg
  have Ap := betaScaledLeading_pos γ
  have A₁ : A ≤ 1 := by
    have H := pow_le_pow_left₀ G.1 G.2 2
    unfold A betaScaledLeading
    nlinarith only [H]
  have oD : IsOpen D := betaTimeSector_open.inter isOpen_ball
  have cD : Convex ℝ D := betaTimeSector_convex.inter (convex_ball _ _)
  have dp {s : ℂ} (hs : s ∈ D) : ‖s‖ < 21/100 := by simpa only [mem_ball,dist_zero_right] using hs.2
  have aF : AnalyticOnNhd ℂ F D := fun v hv =>
    (analyticAt_const.mul (betaScaledTimeRoot_analytic hv.1)).mul (betaSectorDensity_analytic hg v hv.1)
  have aH : AnalyticOnNhd ℂ H D := by
    intro v hv
    have h : W v ∈ ball (0:ℂ) (3/5) := by
      simpa only [W,mem_ball,dist_zero_right] using betaScaledTimeRoot_bound hg (dp hv)
    exact analyticAt_const.mul ((betaScaledDensityPair_analytic G (W v) h).comp (betaScaledTimeRoot_analytic hv.1))
  have uD : HasDerivAt U 1 0 := by
    have e := (betaScaledInverse_deriv G (by norm_num : ‖(0:ℂ)‖ < 3/5)).differentiableAt.hasDerivAt
    rwa [betaScaledInverse_deriv_at_zero G] at e
  have small : (fun w => U w-w) =o[𝓝 (0:ℂ)] (fun w : ℂ => w) := by
    have u₀ : U 0 = 0 := betaScaledInverse_zero G
    simpa only [u₀,sub_zero,smul_eq_mul,mul_one] using uD.isLittleO
  obtain ⟨δ,δp,δB⟩ := Metric.mem_nhds_iff.mp (small.bound (show (0:ℝ) < 1/2 by norm_num))
  let r := min (δ/2) (1/4)
  have rp : 0 < r := lt_min (half_pos δp) (by norm_num)
  have rδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self δp)
  have r₄ : r ≤ 1/4 := min_le_right _ _
  have inB (w : ℂ) (h : ‖w‖ = r) : w ∈ ball (0:ℂ) δ := by
    simpa only [mem_ball,dist_zero_right,h] using rδ
  have rGe : ‖(r:ℂ)‖ = r := Complex.norm_of_nonneg rp.le
  have J := δB (inB (r:ℂ) rGe)
  have K := δB (inB (-(r:ℂ)) (by rw [norm_neg,rGe]))
  have B₁ : 0 < (U (r:ℂ)).re := by
    have b := (abs_re_le_norm (U (r:ℂ)-(r:ℂ))).trans J
    rw [sub_re,ofReal_re,rGe] at b
    linarith only [(abs_le.mp b).1,rp]
  have B₂ : (U (-(r:ℂ))).re < 0 := by
    have b := (abs_re_le_norm (U (-(r:ℂ))-(-(r:ℂ)))).trans K
    rw [sub_re,neg_re,ofReal_re,norm_neg,rGe] at b
    linarith only [(abs_le.mp b).2,rp]
  let b : ℝ := A*r^2
  have bp : 0 < b := mul_pos Ap (pow_pos rp _)
  have bl : b < 21/100 := by
    have k := pow_le_pow_left₀ rp.le r₄ 2
    exact ((mul_le_of_le_one_left (sq_nonneg r) A₁).trans k).trans_lt (by norm_num)
  have bD : (b:ℂ) ∈ D := by
    refine ⟨?_,?_⟩
    · change 0 < (b:ℂ).re ∧ |(b:ℂ).im| < (11/10)*(b:ℂ).re
      simp only [ofReal_re,ofReal_im,abs_zero]
      exact ⟨bp,mul_pos (by norm_num) bp⟩
    · simpa only [mem_ball,dist_zero_right,Complex.norm_of_nonneg bp.le] using bl
  have z : W (b:ℂ) = (r:ℂ) := by
    rw [show W (b:ℂ) = (Real.sqrt (b/A):ℂ) from betaScaledTimeRoot_ofReal g bp.le,
      show b/A = r^2 by unfold b; rw [mul_comm,mul_div_cancel_right₀ _ Ap.ne'],Real.sqrt_sq rp.le]
  have cW := (betaScaledTimeRoot_analytic (g := g) bD.1).continuousAt
  have wz : ‖W (b:ℂ)‖ < 3/5 := betaScaledTimeRoot_bound hg (dp bD)
  have aU₁ := (betaScaledInverse_deriv G wz).continuousAt
  have aU₂ := (betaScaledInverse_deriv G (by simpa only [norm_neg] using wz : ‖-W (b:ℂ)‖ < 3/5)).continuousAt
  have c₁ : ContinuousAt (fun t => (U (W t)).re) (b:ℂ) := continuous_re.continuousAt.comp (aU₁.comp cW)
  have cNeg : ContinuousAt (fun t => -W t) (b:ℂ) := by
    change ContinuousAt (-W) (b:ℂ)
    exact cW.neg
  have cNegU : ContinuousAt (fun t => U (-W t)) (b:ℂ) := by
    have a : Tendsto U (𝓝 (-W (b:ℂ))) (𝓝 (U (-W (b:ℂ)))) := aU₂
    have n : Tendsto (fun t => -W t) (𝓝 (b:ℂ)) (𝓝 (-W (b:ℂ))) := cNeg
    exact a.comp n
  have c₂ : ContinuousAt (fun t => (U (-W t)).re) (b:ℂ) := continuous_re.continuousAt.comp cNegU
  have P : 0 < (U (W (b:ℂ))).re := by rw [z]; exact B₁
  have N : (U (-W (b:ℂ))).re < 0 := by rw [z]; exact B₂
  have Eq : F =ᶠ[𝓝 (b:ℂ)] H := by
    filter_upwards [oD.mem_nhds bD,continuousAt_const.eventually_lt c₁ P,c₂.eventually_lt continuousAt_const N]
      with v hv p n
    exact betaScaledPair_match hg hv.1 (dp hv) p n
  exact aF.eqOn_of_preconnected_of_eventuallyEq aH cD.isPreconnected bD Eq
    ⟨ht,by simpa only [mem_ball,dist_zero_right] using hn⟩

end GLZ.WaveNodes
