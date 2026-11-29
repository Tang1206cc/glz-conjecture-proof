module

public import GLZ.BetaQuadraticBounds
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-! The local normalized Beta coordinate is inverted by a contraction.
The proof uses explicit derivative and disk-invariance bounds. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric Filter
open scoped Topology

noncomputable def betaSquareRoot (g : ℝ) (w : ℂ) : ℂ :=
  betaQuadraticFactor g w ^ (1/2:ℂ)

theorem betaSquareRoot_sq (g : ℝ) (w : ℂ) :
    (betaSquareRoot g w)^2 = betaQuadraticFactor g w := by
  rw [betaSquareRoot,← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]

private theorem cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z^(1/2:ℂ)).re := by
  have nz : z ≠ 0 := fun e => hz.ne' (by rw [e,zero_re])
  have r := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have e : (Complex.log z*(1/2:ℂ)).im = z.arg/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
    simp only [mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,Complex.log_im]
    ring
  rw [Complex.cpow_def_of_ne_zero nz,Complex.exp_re,e]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [r.1,Real.pi_pos],by linarith [r.2,Real.pi_pos]⟩)

private theorem betaQuadraticFactor_re_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) : 493/1000 ≤ (betaQuadraticFactor g w).re := by
  have B := (betaQuadratic_ball_bounds hg hw).1
  have e := (abs_le.mp ((abs_re_le_norm (betaQuadraticFactor g w-1)).trans B)).1
  rw [sub_re,one_re] at e
  linarith only [e]

theorem betaSquareRoot_bounds {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    7/10 ≤ (betaSquareRoot g w).re ∧ ‖betaSquareRoot g w-1‖ ≤ 299/1000 := by
  let S := betaSquareRoot g w
  let Q := betaQuadraticFactor g w
  have hQ := betaQuadraticFactor_re_bound hg hw
  have SR : 0 < S.re := cpow_half_re_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 493/1000) hQ)
  have rep : S.re^2-S.im^2 = Q.re := by
    have e := congrArg Complex.re (betaSquareRoot_sq g w)
    simpa only [pow_two,mul_re] using e
  have lower : 7/10 ≤ S.re := by
    by_contra! h
    have t := pow_lt_pow_left₀ h SR.le (by decide : (2:ℕ) ≠ 0)
    nlinarith only [hQ,rep,t,sq_nonneg S.im]
  have up : (17/10:ℝ) ≤ ‖S+1‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re,one_re]
    linarith only [lower]
  have P : ‖S-1‖*‖S+1‖ ≤ 507/1000 := by
    rw [← norm_mul,show (S-1)*(S+1) = S^2-1 by ring,betaSquareRoot_sq]
    exact (betaQuadratic_ball_bounds hg hw).1
  refine ⟨lower,?_⟩
  linarith only [P,mul_le_mul_of_nonneg_left up (norm_nonneg (S-1))]

theorem betaSquareRoot_derivative {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    HasDerivAt (betaSquareRoot g) (betaQuadraticSlope g w/(2*betaSquareRoot g w)) w := by
  let Q := betaQuadraticFactor g w
  let d := (1/2:ℂ)*Q^((1/2:ℂ)-1)*betaQuadraticSlope g w
  have hp : 0 < Q.re := (show (0:ℝ) < 493/1000 by norm_num).trans_le (betaQuadraticFactor_re_bound hg hw)
  have HQ := betaQuadraticFactor_deriv hg.1 w
  have HD : HasDerivAt (betaSquareRoot g) d w :=
    HQ.cpow_const (mem_slitPlane_iff.mpr (Or.inl hp))
  have sq := HD.pow 2
  have e : (betaSquareRoot g)^2 = betaQuadraticFactor g := funext (betaSquareRoot_sq g)
  rw [e] at sq
  have D : (2:ℂ)*betaSquareRoot g w*d = betaQuadraticSlope g w := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using sq.deriv.symm.trans HQ.deriv
  have ne : betaSquareRoot g w ≠ 0 := by
    have pos := (show (0:ℝ) < 7/10 by norm_num).trans_le (betaSquareRoot_bounds hg hw).1
    exact fun e => pos.ne' (by rw [e,zero_re])
  convert HD using 1
  apply (div_eq_iff (mul_ne_zero (by norm_num) ne)).mpr
  rw [mul_comm d (2*betaSquareRoot g w)]
  exact D.symm

noncomputable def betaLocalCoordinate (g : ℝ) (w : ℂ) : ℂ := w*betaSquareRoot g w

noncomputable def betaLocalSlope (g : ℝ) (w : ℂ) : ℂ :=
  betaSquareRoot g w+w*(betaQuadraticSlope g w/(2*betaSquareRoot g w))

theorem betaLocalCoordinate_derivative {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {w : ℂ} (hw : ‖w‖ ≤ 1/2) : HasDerivAt (betaLocalCoordinate g) (betaLocalSlope g w) w := by
  have D := (hasDerivAt_id w).mul (betaSquareRoot_derivative hg hw)
  change HasDerivAt (betaLocalCoordinate g) _ w at D
  simpa only [betaLocalSlope,id_eq,one_mul] using D

theorem betaLocalSlope_near_one {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {w : ℂ}
    (hw : ‖w‖ ≤ 1/2) : ‖betaLocalSlope g w-1‖ ≤ 71/100 := by
  let S := betaSquareRoot g w
  have l : (7/10:ℝ) ≤ ‖S‖ := (betaSquareRoot_bounds hg hw).1.trans (re_le_norm _)
  have q := (betaQuadratic_ball_bounds hg hw).2
  have B : ‖w*(betaQuadraticSlope g w/(2*S))‖ ≤ (1/2:ℝ)*(114/100)/(14/10) := by
    rw [← mul_div_assoc,norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact div_le_div₀ (by norm_num)
      (mul_le_mul hw q (norm_nonneg _) (by norm_num)) (by norm_num)
      (by linarith only [l])
  rw [betaLocalSlope,show S+w*(betaQuadraticSlope g w/(2*S))-1 =
    (S-1)+w*(betaQuadraticSlope g w/(2*S)) by ring]
  linarith only [norm_add_le (S-1) (w*(betaQuadraticSlope g w/(2*S))),B,(betaSquareRoot_bounds hg hw).2]

private noncomputable def betaContractionConstant : NNReal := ⟨71/100,by norm_num⟩

private theorem betaLocalCoordinate_correction_lipschitz {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) (p : ℂ) :
    LipschitzOnWith betaContractionConstant (fun w => p+w-betaLocalCoordinate g w) (closedBall 0 (1/2)) := by
  apply (convex_closedBall (0:ℂ) (1/2)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun w => 1-betaLocalSlope g w)
  · intro w hw
    have M : ‖w‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hw
    exact (((hasDerivAt_id w).const_add p).sub (betaLocalCoordinate_derivative hg M)).hasDerivWithinAt
  · intro w hw
    have M : ‖w‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_zero_right] using hw
    change ‖1-betaLocalSlope g w‖ ≤ 71/100
    rw [norm_sub_rev]
    exact betaLocalSlope_near_one hg M

theorem betaLocalCoordinate_inverse_exists {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ ≤ 3504/10000) :
    ∃! w : ℂ, ‖w‖ < 1/2 ∧ betaLocalCoordinate g w = p := by
  let f (w : ℂ) := p+w-betaLocalCoordinate g w
  let s := closedBall (0:ℂ) (1/2)
  let K := betaContractionConstant
  have M {w : ℂ} (hw : w ∈ s) : ‖f w‖ < 1/2 := by
    have B : ‖w‖ ≤ 1/2 := by simpa only [s,mem_closedBall,dist_zero_right] using hw
    have e : f w = p+w*(1-betaSquareRoot g w) := by unfold f betaLocalCoordinate; ring
    rw [e]
    have t := norm_add_le p (w*(1-betaSquareRoot g w))
    rw [norm_mul,norm_sub_rev] at t
    have u := mul_le_mul B (betaSquareRoot_bounds hg B).2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith only [hp,t,u]
  have close : MapsTo f s s := fun w hw => by
    simpa only [s,mem_closedBall,dist_zero_right] using (M hw).le
  have L : LipschitzOnWith K f s := betaLocalCoordinate_correction_lipschitz hg p
  have contract : ContractingWith K (close.restrict f s s) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (71/100:ℝ) < 1
      norm_num
    · intro x y
      exact L.dist_le_mul x x.2 y y.2
  have hc : IsComplete s := isClosed_closedBall.isComplete
  have h0 : (0:ℂ) ∈ s := by simp [s]
  obtain ⟨w,hw,fix,_,_⟩ := contract.exists_fixedPoint' hc close h0 (edist_ne_top _ _)
  have eq : f w = w := fix
  have sol : betaLocalCoordinate g w = p := by
    change p+w-betaLocalCoordinate g w = w at eq
    linear_combination -eq
  refine ⟨w,⟨by simpa only [eq] using M hw,sol⟩,?_⟩
  intro y hy
  have ey : f y = y := by unfold f; rw [hy.2]; ring
  have ys : y ∈ s := by simpa only [s,mem_closedBall,dist_zero_right] using hy.1.le
  have D := L.dist_le_mul y ys w hw
  rw [ey,eq] at D
  change dist y w ≤ (71/100:ℝ)*dist y w at D
  exact dist_eq_zero.mp (by linarith only [D,dist_nonneg (x := y) (y := w)])

noncomputable def betaLocalInverse (g : ℝ) (p : ℂ) : ℂ :=
  Classical.epsilon fun w => ‖w‖ < 1/2 ∧ betaLocalCoordinate g w = p

theorem betaLocalInverse_spec {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ ≤ 3504/10000) :
    ‖betaLocalInverse g p‖ < 1/2 ∧ betaLocalCoordinate g (betaLocalInverse g p) = p :=
  Classical.epsilon_spec (betaLocalCoordinate_inverse_exists hg hp).exists

theorem norm_betaLocalInverse_sub {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ ≤ 3504/10000) :
    ‖betaLocalInverse g p-p‖ ≤ 299/2000 := by
  let w := betaLocalInverse g p
  obtain ⟨hw,E⟩ := betaLocalInverse_spec hg hp
  have e : w-p = w*(1-betaSquareRoot g w) := by
    rw [← E,betaLocalCoordinate]
    change w-w*betaSquareRoot g w = _
    ring
  change ‖w-p‖ ≤ _
  rw [e,norm_mul,norm_sub_rev]
  linarith only [mul_le_mul hw.le (betaSquareRoot_bounds hg hw.le).2
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)]

private theorem betaLocalInverse_lipschitz_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) {p q : ℂ}
    (hp : ‖p‖ ≤ 3504/10000) (hq : ‖q‖ ≤ 3504/10000) :
    ‖betaLocalInverse g p-betaLocalInverse g q‖ ≤ 4*‖p-q‖ := by
  let u := betaLocalInverse g p
  let v := betaLocalInverse g q
  let f (w : ℂ) := (0:ℂ)+w-betaLocalCoordinate g w
  have L : LipschitzOnWith betaContractionConstant f (closedBall 0 (1/2)) :=
    betaLocalCoordinate_correction_lipschitz hg 0
  obtain ⟨hu,up⟩ := betaLocalInverse_spec hg hp
  obtain ⟨hv,vq⟩ := betaLocalInverse_spec hg hq
  have h₁ : u ∈ closedBall (0:ℂ) (1/2) := by simpa only [mem_closedBall,dist_zero_right] using hu.le
  have h₂ : v ∈ closedBall (0:ℂ) (1/2) := by simpa only [mem_closedBall,dist_zero_right] using hv.le
  have B : ‖f u-f v‖ ≤ (71/100:ℝ)*‖u-v‖ := by
    have h := L.dist_le_mul u h₁ v h₂
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h
  have e : u-v = (p-q)+(f u-f v) := by
    unfold f
    rw [show betaLocalCoordinate g u = p from up,show betaLocalCoordinate g v = q from vq]
    ring
  have H : ‖u-v‖ ≤ ‖p-q‖+‖f u-f v‖ := by rw [e]; exact norm_add_le (p-q) (f u-f v)
  linarith only [H,B,norm_nonneg (u-v)]

theorem betaLocalInverse_derivative {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ < 3504/10000) :
    HasDerivAt (betaLocalInverse g) (betaLocalSlope g (betaLocalInverse g p))⁻¹ p := by
  have c : ContinuousAt (betaLocalInverse g) p := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let r := min ((3504/10000-‖p‖)/2) (ε/4)
    have rp : 0 < r := lt_min (half_pos (sub_pos.mpr hp)) (by positivity)
    refine ⟨r,rp,?_⟩
    intro q hq
    have t : ‖q-p‖ < r := by simpa only [dist_eq_norm] using hq
    have v : ‖q‖ ≤ 3504/10000 := by
      have h := norm_add_le (q-p) p
      rw [sub_add_cancel] at h
      linarith only [h,t,show r ≤ (3504/10000-‖p‖)/2 from min_le_left _ _,hp]
    rw [dist_eq_norm]
    linarith only [t,show r ≤ ε/4 from min_le_right _ _,betaLocalInverse_lipschitz_bound hg v hp.le]
  have h := (betaLocalInverse_spec hg hp.le).1
  have ne : betaLocalSlope g (betaLocalInverse g p) ≠ 0 := by
    intro e
    have B := betaLocalSlope_near_one hg h.le
    rw [e,zero_sub,norm_neg,norm_one] at B
    norm_num at B
  have ev : ∀ᶠ q in 𝓝 p, betaLocalCoordinate g (betaLocalInverse g q) = q := by
    have hq : p ∈ ball (0:ℂ) (3504/10000) := by simpa only [mem_ball,dist_zero_right] using hp
    filter_upwards [isOpen_ball.mem_nhds hq] with q hq'
    have P : ‖q‖ ≤ 3504/10000 := by simpa only [dist_zero_right] using (mem_ball.mp hq').le
    exact (betaLocalInverse_spec hg P).2
  exact HasDerivAt.of_local_left_inverse c (betaLocalCoordinate_derivative hg h.le) ne ev

end GLZ.WaveNodes
