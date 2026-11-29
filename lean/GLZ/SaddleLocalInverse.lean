module

public import GLZ.SaddleQuadratic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-! The normalized saddle has a single analytic inverse on a fixed disk.
The contraction also bounds how far that inverse moves from the identity. -/

@[expose] public section

namespace GLZ.PositivePhase

open Complex Set Metric Filter
open scoped Topology

noncomputable def saddleSquareRoot (β : ℝ) (w : ℂ) : ℂ :=
  saddleQuadratic β w ^ (1/2:ℂ)

theorem saddleSquareRoot_sq (β : ℝ) (w : ℂ) :
    saddleSquareRoot β w ^ 2 = saddleQuadratic β w := by
  rw [saddleSquareRoot,← Complex.cpow_nat_mul,
    show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one]

private theorem quadratic_re {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) : 3/5 ≤ (saddleQuadratic β w).re := by
  have h := (abs_le.mp ((abs_re_le_norm (saddleQuadratic β w-1)).trans
    (saddleQuadratic_disk_bounds hβ hw).1)).1
  rw [sub_re,one_re] at h
  linarith only [h]

theorem saddleSquareRoot_bounds {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    77/100 ≤ (saddleSquareRoot β w).re ∧ ‖saddleSquareRoot β w-1‖ ≤ 23/100 := by
  let S := saddleSquareRoot β w
  let F := saddleQuadratic β w
  have hF := quadratic_re hβ hw
  have f₀ : 0 < F.re := (by norm_num : (0:ℝ) < 3/5).trans_le hF
  have nF : F ≠ 0 := fun e => f₀.ne' (by rw [e,zero_re])
  have a := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl f₀))
  have H : (Complex.log F*(1/2:ℂ)).im = F.arg/2 := by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num]
    simp only [mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,Complex.log_im]
    ring
  have sp : 0 < S.re := by
    change 0 < (F^(1/2:ℂ)).re
    rw [Complex.cpow_def_of_ne_zero nF,Complex.exp_re,H]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith only [a.1,Real.pi_pos],by linarith only [a.2,Real.pi_pos]⟩)
  have q : S.re^2-S.im^2 = F.re := by
    simpa only [pow_two,mul_re] using congrArg Complex.re (saddleSquareRoot_sq β w)
  have l : 77/100 ≤ S.re := by
    by_contra! hi
    have e := pow_lt_pow_left₀ hi sp.le (by decide : (2:ℕ) ≠ 0)
    nlinarith only [q,e,hF,sq_nonneg S.im]
  have L : (177/100:ℝ) ≤ ‖S+1‖ := by
    apply le_trans _ (re_le_norm _)
    rw [add_re,one_re]
    linarith only [l]
  have P : ‖S-1‖*‖S+1‖ ≤ 2/5 := by
    rw [← norm_mul,show (S-1)*(S+1) = S^2-1 by ring,saddleSquareRoot_sq]
    exact (saddleQuadratic_disk_bounds hβ hw).1
  exact ⟨l,by linarith only [P,mul_le_mul_of_nonneg_left L (norm_nonneg (S-1))]⟩

theorem saddleSquareRoot_deriv {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasDerivAt (saddleSquareRoot β) (saddleQuadraticSlope β w/(2*saddleSquareRoot β w)) w := by
  let F := saddleQuadratic β w
  let S := saddleSquareRoot β w
  let d := (1/2:ℂ)*F^(1/2-1:ℂ)*saddleQuadraticSlope β w
  have p : 0 < F.re := (by norm_num : (0:ℝ) < 3/5).trans_le (quadratic_re hβ hw)
  have df := saddleQuadratic_deriv β w
  have ds : HasDerivAt (saddleSquareRoot β) d w :=
    df.cpow_const (mem_slitPlane_iff.mpr (Or.inl p))
  have dq := ds.pow 2
  have e : (saddleSquareRoot β)^2 = saddleQuadratic β := funext (saddleSquareRoot_sq β)
  rw [e] at dq
  have Q : (2:ℂ)*S*d = saddleQuadraticSlope β w := by
    simpa only [S,Nat.cast_ofNat,Nat.reduceSub,pow_one] using dq.deriv.symm.trans df.deriv
  have sp : 0 < S.re := (by norm_num : (0:ℝ) < 77/100).trans_le
    (saddleSquareRoot_bounds hβ hw).1
  have sn : S ≠ 0 := fun a => sp.ne' (by rw [a,zero_re])
  convert ds using 1
  apply (div_eq_iff (mul_ne_zero (by norm_num) sn)).mpr
  rw [mul_comm d (2*S)]
  exact Q.symm

noncomputable def saddleCoordinate (β : ℝ) (w : ℂ) : ℂ := w*saddleSquareRoot β w

noncomputable def saddleCoordinateSlope (β : ℝ) (w : ℂ) : ℂ :=
  saddleSquareRoot β w+w*(saddleQuadraticSlope β w/(2*saddleSquareRoot β w))

theorem saddleCoordinate_deriv {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasDerivAt (saddleCoordinate β) (saddleCoordinateSlope β w) w := by
  have d := (hasDerivAt_id w).mul (saddleSquareRoot_deriv hβ hw)
  change HasDerivAt (saddleCoordinate β) _ w at d
  simpa only [saddleCoordinateSlope,id_eq,one_mul] using d

theorem saddleCoordinateSlope_near_one {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖saddleCoordinateSlope β w-1‖ ≤ 33/50 := by
  let S := saddleSquareRoot β w
  have l : (77/100:ℝ) ≤ ‖S‖ := (saddleSquareRoot_bounds hβ hw).1.trans (re_le_norm _)
  have q := (saddleQuadratic_disk_bounds hβ hw).2
  have b : ‖w*(saddleQuadraticSlope β w/(2*S))‖ ≤ (13/20:ℝ)/(154/100) := by
    rw [← mul_div_assoc,norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact div_le_div₀ (by norm_num)
      (by simpa only [one_mul] using mul_le_mul hw q (norm_nonneg _) zero_le_one)
      (by norm_num) (by linarith only [l])
  rw [saddleCoordinateSlope,show S+w*(saddleQuadraticSlope β w/(2*S))-1 =
    (S-1)+w*(saddleQuadraticSlope β w/(2*S)) by ring]
  linarith only [norm_add_le (S-1) (w*(saddleQuadraticSlope β w/(2*S))),
    b,(saddleSquareRoot_bounds hβ hw).2]

private noncomputable def saddleContractionConstant : NNReal := ⟨33/50,by norm_num⟩

private theorem saddle_correction_lipschitz {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2)) (p : ℂ) :
    LipschitzOnWith saddleContractionConstant (fun w => p+w-saddleCoordinate β w) (closedBall 0 1) := by
  apply (convex_closedBall (0:ℂ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun w => 1-saddleCoordinateSlope β w)
  · intro w hw
    have M : ‖w‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hw
    exact (((hasDerivAt_id w).const_add p).sub (saddleCoordinate_deriv hβ M)).hasDerivWithinAt
  · intro w hw
    have M : ‖w‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hw
    change ‖1-saddleCoordinateSlope β w‖ ≤ 33/50
    rw [norm_sub_rev]
    exact saddleCoordinateSlope_near_one hβ M

theorem saddleCoordinate_inverse_exists {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 19/25) : ∃! w : ℂ, ‖w‖ < 1 ∧ saddleCoordinate β w = p := by
  let f (w : ℂ) := p+w-saddleCoordinate β w
  let s := closedBall (0:ℂ) 1
  let K := saddleContractionConstant
  have M {w : ℂ} (hw : w ∈ s) : ‖f w‖ < 1 := by
    have b : ‖w‖ ≤ 1 := by simpa only [s,mem_closedBall,dist_zero_right] using hw
    have e : f w = p+w*(1-saddleSquareRoot β w) := by unfold f saddleCoordinate; ring
    rw [e]
    have t := norm_add_le p (w*(1-saddleSquareRoot β w))
    rw [norm_mul,norm_sub_rev] at t
    have u := mul_le_mul b (saddleSquareRoot_bounds hβ b).2 (norm_nonneg _) zero_le_one
    linarith only [hp,t,u]
  have close : MapsTo f s s := fun w hw => by
    simpa only [s,mem_closedBall,dist_zero_right] using (M hw).le
  have L : LipschitzOnWith K f s := saddle_correction_lipschitz hβ p
  have contract : ContractingWith K (close.restrict f s s) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change (33/50:ℝ) < 1
      norm_num
    · intro x y
      exact L.dist_le_mul x x.2 y y.2
  have hc : IsComplete s := isClosed_closedBall.isComplete
  have h₀ : (0:ℂ) ∈ s := by simp [s]
  obtain ⟨w,hw,fix,_,_⟩ := contract.exists_fixedPoint' hc close h₀ (edist_ne_top _ _)
  have eq : f w = w := fix
  have sol : saddleCoordinate β w = p := by
    change p+w-saddleCoordinate β w = w at eq
    linear_combination -eq
  refine ⟨w,⟨by simpa only [eq] using M hw,sol⟩,?_⟩
  intro y hy
  have ey : f y = y := by unfold f; rw [hy.2]; ring
  have ys : y ∈ s := by simpa only [s,mem_closedBall,dist_zero_right] using hy.1.le
  have D := L.dist_le_mul y ys w hw
  rw [ey,eq] at D
  change dist y w ≤ (33/50:ℝ)*dist y w at D
  exact dist_eq_zero.mp (by linarith only [D,dist_nonneg (x := y) (y := w)])

noncomputable def saddleLocalInverse (β : ℝ) (p : ℂ) : ℂ :=
  Classical.epsilon fun w => ‖w‖ < 1 ∧ saddleCoordinate β w = p

theorem saddleLocalInverse_spec {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 19/25) :
    ‖saddleLocalInverse β p‖ < 1 ∧ saddleCoordinate β (saddleLocalInverse β p) = p :=
  Classical.epsilon_spec (saddleCoordinate_inverse_exists hβ hp).exists

theorem norm_saddleLocalInverse_sub {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 19/25) : ‖saddleLocalInverse β p-p‖ ≤ 23/100 := by
  let w := saddleLocalInverse β p
  obtain ⟨hw,E⟩ := saddleLocalInverse_spec hβ hp
  have e : w-p = w*(1-saddleSquareRoot β w) := by
    rw [← E,saddleCoordinate]
    change w-w*saddleSquareRoot β w = _
    ring
  change ‖w-p‖ ≤ _
  rw [e,norm_mul,norm_sub_rev]
  exact (mul_le_mul hw.le (saddleSquareRoot_bounds hβ hw.le).2
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem saddleLocalInverse_lipschitz_bound {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p q : ℂ} (hp : ‖p‖ ≤ 19/25) (hq : ‖q‖ ≤ 19/25) :
    ‖saddleLocalInverse β p-saddleLocalInverse β q‖ ≤ 3*‖p-q‖ := by
  let u := saddleLocalInverse β p
  let v := saddleLocalInverse β q
  let f (w : ℂ) := (0:ℂ)+w-saddleCoordinate β w
  have L : LipschitzOnWith saddleContractionConstant f (closedBall 0 1) :=
    saddle_correction_lipschitz hβ 0
  obtain ⟨hu,up⟩ := saddleLocalInverse_spec hβ hp
  obtain ⟨hv,vq⟩ := saddleLocalInverse_spec hβ hq
  have h₁ : u ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hu.le
  have h₂ : v ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hv.le
  have B : ‖f u-f v‖ ≤ (33/50:ℝ)*‖u-v‖ := by
    have h := L.dist_le_mul u h₁ v h₂
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h
  have e : u-v = (p-q)+(f u-f v) := by
    unfold f
    rw [show saddleCoordinate β u = p from up,show saddleCoordinate β v = q from vq]
    ring
  have H : ‖u-v‖ ≤ ‖p-q‖+‖f u-f v‖ := by rw [e]; exact norm_add_le (p-q) (f u-f v)
  linarith only [H,B,norm_nonneg (u-v)]

theorem saddleLocalInverse_deriv {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ < 19/25) :
    HasDerivAt (saddleLocalInverse β) (saddleCoordinateSlope β (saddleLocalInverse β p))⁻¹ p := by
  have c : ContinuousAt (saddleLocalInverse β) p := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    let r := min ((19/25-‖p‖)/2) (ε/3)
    have rp : 0 < r := lt_min (half_pos (sub_pos.mpr hp)) (by positivity)
    refine ⟨r,rp,?_⟩
    intro q hq
    have t : ‖q-p‖ < r := by simpa only [dist_eq_norm] using hq
    have v : ‖q‖ ≤ 19/25 := by
      have h := norm_add_le (q-p) p
      rw [sub_add_cancel] at h
      linarith only [h,t,show r ≤ (19/25-‖p‖)/2 from min_le_left _ _,hp]
    rw [dist_eq_norm]
    linarith only [t,show r ≤ ε/3 from min_le_right _ _,saddleLocalInverse_lipschitz_bound hβ v hp.le]
  have h := (saddleLocalInverse_spec hβ hp.le).1
  have ne : saddleCoordinateSlope β (saddleLocalInverse β p) ≠ 0 := by
    intro e
    have b := saddleCoordinateSlope_near_one hβ h.le
    rw [e,zero_sub,norm_neg,norm_one] at b
    norm_num at b
  have ev : ∀ᶠ q in 𝓝 p, saddleCoordinate β (saddleLocalInverse β q) = q := by
    have q : p ∈ ball (0:ℂ) (19/25) := by simpa only [mem_ball,dist_zero_right] using hp
    filter_upwards [isOpen_ball.mem_nhds q] with q hq
    exact (saddleLocalInverse_spec hβ (by simpa only [dist_zero_right] using (mem_ball.mp hq).le)).2
  exact HasDerivAt.of_local_left_inverse c (saddleCoordinate_deriv hβ h.le) ne ev

theorem saddleLocalInverse_quadratic {W β : ℝ} (hβ : β ∈ Ioo (0:ℝ) (Real.pi/2))
    {p : ℂ} (hp : ‖p‖ ≤ 19/25) :
    saddleParameter W (Real.cos β) ((β:ℂ)*I+(β:ℂ)*saddleLocalInverse β p)-saddleValue W β =
      ((β^2*Real.sin β:ℝ):ℂ)*p^2 := by
  let w := saddleLocalInverse β p
  rw [saddleParameter_quadratic hβ]
  have E := congrArg (fun z : ℂ => z^2) (saddleLocalInverse_spec hβ hp).2
  change (w*saddleSquareRoot β w)^2 = p^2 at E
  rw [mul_pow,saddleSquareRoot_sq] at E
  rw [mul_assoc]
  exact congrArg (fun z : ℂ => ((β^2*Real.sin β:ℝ):ℂ)*z) E

end GLZ.PositivePhase
