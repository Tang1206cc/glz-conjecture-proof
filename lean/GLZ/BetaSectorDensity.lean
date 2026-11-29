module

public import GLZ.BetaSectorInverse
import Mathlib.Analysis.Calculus.MeanValue

/-! The Beta pushforward density has a complex continuation with a
uniform integrable singularity of order one half at zero. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

private theorem betaSector_linear_factor (g : ℝ) (z : ℂ) :
    (g:ℂ)*(1-z^2)-2*z =
      -(z-(betaStationary g:ℂ))*(2+(g:ℂ)*(z+(betaStationary g:ℂ))) := by
  have e := congrArg Complex.ofReal (betaStationary_spec g).2.1
  push_cast at e
  linear_combination e

private theorem betaStationary_small {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    0 ≤ betaStationary g ∧ betaStationary g ≤ 1/2 := by
  have p : (1:ℝ) ≤ Real.sqrt (1+g^2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg g])
  unfold betaStationary
  exact ⟨div_nonneg hg.1 (by positivity),(div_le_iff₀ (by positivity)).mpr (by linarith [hg.2])⟩

private theorem betaSectorFun_norm_deriv {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖deriv (betaSectorFun g) z‖ ≤ 36*‖z-(betaStationary g:ℂ)‖ := by
  rw [(betaSectorFun_deriv g z).deriv,betaSector_linear_factor,norm_mul,norm_mul,norm_neg,norm_exp]
  have q := betaStationary_small hg
  have first : Real.exp (((g:ℂ)*z).re) ≤ 8 := by
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by
        simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
        calc
          g*z.re ≤ g*2 := mul_le_mul_of_nonneg_left ((re_le_norm z).trans hz) hg.1
          _ ≤ 2 := by linarith [hg.2])
      _ ≤ 8 := by
        rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
        have e := Real.exp_pos 1
        have h : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
        nlinarith only [mul_le_mul h h e.le (by norm_num : (0:ℝ) ≤ 11/4)]
  have second : ‖2+(g:ℂ)*(z+(betaStationary g:ℂ))‖ ≤ 9/2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_real,Real.norm_of_nonneg hg.1,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    have P : ‖z+(betaStationary g:ℂ)‖ ≤ 5/2 := by
      apply (norm_add_le _ _).trans
      rw [norm_real,Real.norm_of_nonneg q.1]
      linarith [q.2]
    nlinarith only [mul_le_mul hg.2 P (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  calc
    _ ≤ 8*(‖z-(betaStationary g:ℂ)‖*(9/2)) :=
      mul_le_mul first (mul_le_mul_of_nonneg_left second (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

private theorem betaTimeSector_norm_lower {t : ℂ} (ht : t ∈ betaTimeSector) :
    (2/3)*‖t‖ ≤ t.re := by
  have hp : 0 < t.re := ht.1
  have h₂ : |t.im| ≤ (11/10)*t.re := ht.2.le
  have h₃ := mul_le_mul h₂ h₂ (abs_nonneg _) (by positivity : 0 ≤ (11/10)*t.re)
  have h₄ : ‖t‖^2 = t.re^2+t.im^2 := by rw [Complex.sq_norm,normSq_apply]; ring
  rw [← sq,← sq,sq_abs] at h₃
  by_contra! e
  have h := mul_lt_mul_of_pos_right e (by positivity : 0 < (2/3)*‖t‖ + t.re)
  nlinarith only [h₃,h₄,h,sq_nonneg t.re]

private theorem betaTarget_gap {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ}
    (ht : t ∈ betaTimeSector) :
    (2/5)*min 1 ‖t‖ ≤ ‖betaSectorTarget g t-(Real.exp (betaPeak g):ℂ)‖ := by
  have p : 0 < t.re := ht.1
  have dn : 0 ≤ min 1 ‖t‖ := le_min zero_le_one (norm_nonneg _)
  have ub : min 1 ‖t‖ ≤ 1 := min_le_left _ _
  have xr : (2/3)*min 1 ‖t‖ ≤ t.re :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans (betaTimeSector_norm_lower ht)
  have e : Real.exp (-t.re) ≤ (1+t.re)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp t.re)
  have L : (2/5)*min 1 ‖t‖ ≤ 1-Real.exp (-t.re) := by
    refine le_trans ?_ (sub_le_sub_left e _)
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+t.re by positivity)).mp
    rw [sub_mul,one_mul,inv_mul_cancel₀ (by positivity : 1+t.re ≠ 0),add_sub_cancel_left]
    have z := mul_le_mul_of_nonneg_right ub p.le
    nlinarith only [xr,z]
  unfold betaSectorTarget
  rw [show (betaPeak g:ℂ)-t = (betaPeak g:ℂ)+(-t) by ring,Complex.exp_add,
    ← ofReal_exp,← mul_sub_one,norm_mul,norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have q := norm_sub_norm_le (1:ℂ) (Complex.exp (-t))
  rw [norm_one,norm_exp,neg_re,← norm_sub_rev] at q
  exact L.trans (q.trans (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.one_le_exp (betaPeak_bounds hg).1) (norm_nonneg _)))

private theorem betaSector_distance_lower {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t z : ℂ}
    (ht : t ∈ betaTimeSector) (hz : ‖z‖ ≤ 2) (he : betaSectorFun g z = betaSectorTarget g t) :
    (1/10)*Real.sqrt (min 1 ‖t‖) ≤ ‖z-(betaStationary g:ℂ)‖ := by
  let z₀ : ℂ := (betaStationary g:ℂ)
  let S := Metric.closedBall (0:ℂ) 2 ∩ Metric.closedBall z₀ ‖z-z₀‖
  have z₀₂ : ‖z₀‖ ≤ 2 := by
    have P := betaStationary_small hg
    rw [show z₀ = (betaStationary g:ℂ) from rfl,norm_real,Real.norm_of_nonneg P.1]
    linarith [P.2]
  have hz₀ : z₀ ∈ S :=
    ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using z₀₂),
      Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hzS : z ∈ S :=
    ⟨Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz),
      Metric.mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have d (w : ℂ) (hw : w ∈ S) : ‖deriv (betaSectorFun g) w‖ ≤ 36*‖z-z₀‖ := by
    have D : ‖w‖ ≤ 2 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp hw.1
    apply (betaSectorFun_norm_deriv hg D).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw.2
  have B := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w _ => (betaSectorFun_deriv g w).differentiableAt) d
    ((convex_closedBall _ _).inter (convex_closedBall _ _)) hz₀ hzS
  rw [he,show betaSectorFun g z₀ = _ from betaSectorFun_at_stationary g] at B
  have C := (betaTarget_gap hg ht).trans B
  have mp : 0 ≤ min 1 ‖t‖ := le_min zero_le_one (norm_nonneg _)
  have ms := Real.sq_sqrt mp
  have hN : 0 ≤ ‖z-z₀‖ := norm_nonneg _
  have hS : 0 < Real.sqrt (min 1 ‖t‖) :=
    Real.sqrt_pos_of_pos (lt_min zero_lt_one ((show 0 < t.re from ht.1).trans_le (re_le_norm t)))
  by_contra! h
  change ‖z-z₀‖ < (1/10)*Real.sqrt (min 1 ‖t‖) at h
  have p : 0 < (1/10)*Real.sqrt (min 1 ‖t‖)+‖z-z₀‖ :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hS) hN
  have e := mul_lt_mul_of_pos_right h p
  nlinarith only [ms,C,e,mp]

noncomputable def betaSectorWeight (g : ℝ) (t z : ℂ) : ℂ :=
  Complex.exp (((betaPeak g:ℂ)-t-(g:ℂ)*z)/2)

theorem betaSectorWeight_sq {g : ℝ} {t z : ℂ}
    (h : betaSectorFun g z = betaSectorTarget g t) :
    betaSectorWeight g t z ^ 2 = 1-z^2 := by
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((g:ℂ)*z))
  rw [betaSectorWeight,pow_two,← Complex.exp_add,← Complex.exp_add]
  rw [show (g:ℂ)*z+(((betaPeak g:ℂ)-t-(g:ℂ)*z)/2+
      ((betaPeak g:ℂ)-t-(g:ℂ)*z)/2) = (betaPeak g:ℂ)-t by ring]
  exact h.symm

noncomputable def betaSectorBranchDensity (g : ℝ) (right : Bool) (t : ℂ) : ℂ :=
  let z := betaSectorInverse g right t
  betaSectorWeight g t z/((z-(betaStationary g:ℂ))*(2+(g:ℂ)*(z+(betaStationary g:ℂ))))

noncomputable def betaSectorDensity (g : ℝ) (t : ℂ) : ℂ :=
  betaSectorBranchDensity g true t-betaSectorBranchDensity g false t

theorem betaSectorDensity_analytic {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (betaSectorDensity g) betaTimeSector := by
  have B (right : Bool) (t : ℂ) (ht : t ∈ betaTimeSector) :
      AnalyticAt ℂ (betaSectorBranchDensity g right) t := by
    let z := betaSectorInverse g right
    have az := betaSectorInverse_analyticOnNhd hg right t ht
    have e := betaSectorInverse_spec hg ht right
    have l := betaSector_distance_lower hg ht e.1.le e.2.2
    have pos : 0 < min 1 ‖t‖ :=
      lt_min zero_lt_one ((show 0 < t.re from ht.1).trans_le (re_le_norm t))
    have n : z t-(betaStationary g:ℂ) ≠ 0 := by
      exact norm_pos_iff.mp ((mul_pos (by norm_num) (Real.sqrt_pos_of_pos pos)).trans_le l)
    have v : 2+(g:ℂ)*(z t+(betaStationary g:ℂ)) ≠ 0 := by
      have Q := betaSectorFactor_re_gt hg e.1.le
      intro h
      rw [h,zero_re] at Q
      norm_num at Q
    change AnalyticAt ℂ (fun u => betaSectorWeight g u (z u)/
      ((z u-(betaStationary g:ℂ))*(2+(g:ℂ)*(z u+(betaStationary g:ℂ))))) t
    exact (by unfold betaSectorWeight; fun_prop : AnalyticAt ℂ (fun u => betaSectorWeight g u (z u)) t).div
      (by fun_prop) (mul_ne_zero n v)
  exact fun t ht => (B true t ht).sub (B false t ht)

theorem norm_betaSectorDensity {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ}
    (ht : t ∈ betaTimeSector) :
    ‖betaSectorDensity g t‖ ≤ (225/2)/Real.sqrt (min 1 ‖t‖) := by
  let m := Real.sqrt (min 1 ‖t‖)
  have mp : 0 < m := Real.sqrt_pos_of_pos
    (lt_min zero_lt_one ((show 0 < t.re from ht.1).trans_le (re_le_norm t)))
  have P (right : Bool) : ‖betaSectorBranchDensity g right t‖ ≤ (225/4)/m := by
    obtain ⟨z₂,_,ez⟩ := betaSectorInverse_spec hg ht right
    let z := betaSectorInverse g right t
    have b : ‖betaSectorWeight g t z‖ ≤ 9/4 := by
      have H : ‖betaSectorWeight g t z‖^2 ≤ 5 := calc
        _ = ‖1-z^2‖ := by rw [← norm_pow,betaSectorWeight_sq ez]
        _ ≤ ‖(1:ℂ)‖+‖z^2‖ := norm_sub_le _ _
        _ ≤ 5 := by
          rw [norm_one,norm_pow]
          nlinarith only [mul_le_mul z₂.le z₂.le (norm_nonneg z) (by norm_num : (0:ℝ) ≤ 2)]
      by_contra! h
      nlinarith only [H,mul_lt_mul_of_pos_right h (by positivity : 0 < ‖betaSectorWeight g t z‖+9/4)]
    have d := betaSector_distance_lower hg ht z₂.le ez
    have f := (betaSectorFactor_re_gt hg z₂.le).le.trans (re_le_norm _)
    have bf : m/25 ≤ ‖z-(betaStationary g:ℂ)‖*‖2+(g:ℂ)*(z+(betaStationary g:ℂ))‖ := by
      convert mul_le_mul d f (by norm_num : (0:ℝ) ≤ 2/5) (norm_nonneg _) using 1
      dsimp only [m]
      ring
    unfold betaSectorBranchDensity
    rw [norm_div,norm_mul]
    calc
      _ ≤ (9/4)/(m/25) := div_le_div₀ (by norm_num) b (by positivity) bf
      _ = _ := by ring
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ (225/4)/m+(225/4)/m := add_le_add (P true) (P false)
    _ = _ := by ring

theorem norm_betaSectorDensity_decay {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ}
    (ht : t ∈ betaTimeSector) :
    ‖betaSectorDensity g t‖ ≤ 450*Real.exp (-t.re/2)/Real.sqrt (min 1 ‖t‖) := by
  let m := Real.sqrt (min 1 ‖t‖)
  let u := Real.exp (-t.re/2)
  have mp : 0 < m := Real.sqrt_pos_of_pos
    (lt_min zero_lt_one ((show 0 < t.re from ht.1).trans_le (re_le_norm t)))
  have e₂ : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
      (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
  have P (s : Bool) : ‖betaSectorBranchDensity g s t‖ ≤ 225*u/m := by
    let z := betaSectorInverse g s t
    obtain ⟨h,_,eq⟩ := betaSectorInverse_spec hg ht s
    have zl : -2 ≤ z.re := by
      have A := neg_le_of_abs_le ((abs_re_le_norm z).trans h.le)
      simpa only using A
    have g₀ : -2 ≤ g*z.re := calc
      _ ≤ g*(-2) := by linarith only [hg.2]
      _ ≤ _ := mul_le_mul_of_nonneg_left zl hg.1
    have q : ‖betaSectorWeight g t z‖ ≤ 9*u := by
      have R : ((((betaPeak g:ℂ)-t-(g:ℂ)*z)/2)).re =
          (betaPeak g-t.re-g*z.re)/2 := by
        rw [div_eq_mul_inv,← ofReal_ofNat,← ofReal_inv,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
        simp only [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
        ring
      rw [betaSectorWeight,norm_exp,R]
      calc
        _ ≤ Real.exp (2+(-t.re/2)) := Real.exp_le_exp.mpr (by linarith only [(betaPeak_bounds hg).2,g₀])
        _ = Real.exp 2*u := by rw [Real.exp_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right e₂ (Real.exp_pos _).le
    have d := betaSector_distance_lower hg ht h.le eq
    have f := (betaSectorFactor_re_gt hg h.le).le.trans (re_le_norm _)
    have df : m/25 ≤ ‖z-(betaStationary g:ℂ)‖*‖2+(g:ℂ)*(z+(betaStationary g:ℂ))‖ := by
      convert mul_le_mul d f (by norm_num : (0:ℝ) ≤ 2/5) (norm_nonneg _) using 1
      unfold m
      ring
    unfold betaSectorBranchDensity
    rw [norm_div,norm_mul]
    calc
      _ ≤ 9*u/(m/25) := div_le_div₀ (by unfold u; positivity) q (by positivity) df
      _ = _ := by ring
  exact (norm_sub_le _ _).trans ((add_le_add (P true) (P false)).trans_eq (by ring))

end GLZ.WaveNodes
