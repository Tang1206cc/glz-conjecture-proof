module

public import GLZ.PositiveGammaWeight
public import GLZ.GammaUnitAverage

/-! Bounds for fractional Gamma moments multiplied by the Stirling
weight at a mean-normalized radial scale. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Finset MeasureTheory GLZ.Binet GLZ.GammaExpectation

noncomputable def gammaWeightRatio (a b t u : ℝ) : ℝ := gammaWeight a b (t*u)/gammaWeight a b t

theorem gammaWeightRatio_pos (a b t u : ℝ) : 0 < gammaWeightRatio a b t u := by
  unfold gammaWeightRatio gammaWeight
  positivity

theorem continuousOn_gammaWeightRatio {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ContinuousOn (gammaWeightRatio a b t) (Ioi 0) := by
  have C {b : ℝ} (bp : 0 < b) : ContinuousOn (fun u => realMoment 0 (b*(t*u))) (Ioi (0:ℝ)) := by
    intro u (hu : 0 < u)
    have q := (realMoment_deriv (mul_pos bp (mul_pos ht hu)) 0).continuousAt
    exact (ContinuousAt.comp (f := fun v : ℝ => b*(t*v)) q (by fun_prop)).continuousWithinAt
  unfold gammaWeightRatio gammaWeight logGammaWeight
  exact (Real.continuous_exp.comp_continuousOn ((C ha).sub (C hb))).div_const _

theorem weightedUnitPower {a b t m p : ℝ} (hb : 0 < b) (hab : b ≤ a) (ht : 0 < t)
    (hm : 401 ≤ m) (hp : p ∈ Icc (-3:ℝ) (3/2)) :
    let f := fun u => gammaWeightRatio a b t u*u^p
    UnitIntegrable m f ∧ unitAverage m f ≤ 103/50 := by
  let f (u : ℝ) := gammaWeightRatio a b t u*u^p
  let A (u : ℝ) := u^p
  let B (u : ℝ) := u^(p+1/2)
  have mp : 0 < m := by linarith
  have hA : 0 < m+p := by linarith only [hm,hp.1]
  have hB : 0 < m+(p+1/2) := by linarith only [hm,hp.1]
  have iA : UnitIntegrable m A := unitIntegrable_power mp hA
  have iB : UnitIntegrable m B := unitIntegrable_power mp hB
  have ic : UnitIntegrable m (fun u => A u+B u) := iA.add iB
  have cf : ContinuousOn f (Ioi 0) := by
    apply (continuousOn_gammaWeightRatio (hb.trans_le hab) hb ht).mul
    exact continuousOn_id.rpow_const (fun u (hu : 0 < u) => Or.inl hu.ne')
  have P (u : ℝ) (hu : 0 < u) : |f u| ≤ A u+B u := by
    have f₀ : 0 ≤ f u := mul_nonneg (gammaWeightRatio_pos a b t u).le (Real.rpow_nonneg hu.le _)
    rw [abs_of_nonneg f₀]
    have H : gammaWeightRatio a b t u ≤ 1+Real.sqrt u :=
      (gammaWeight_ratio_bounds hb hab ht hu).2.trans (max_le
        (le_add_of_nonneg_right (Real.sqrt_nonneg u)) (le_add_of_nonneg_left zero_le_one))
    apply (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hu.le p)).trans_eq
    unfold A B
    rw [add_mul,one_mul,Real.sqrt_eq_rpow,← Real.rpow_add hu,add_comm (1/2:ℝ)]
  have I := UnitIntegrable.of_bound mp cf ic P
  refine ⟨I,(le_abs_self _).trans ((abs_unitAverage_le mp ic P).trans ?_)⟩
  rw [unitAverage_add iA iB]
  unfold A B
  rw [unitAverage_power mp hA,unitAverage_power mp hB]
  have a := unitMoment_le_103_extended hm ⟨hp.1,by linarith only [hp.2]⟩
  have b := unitMoment_le_103_extended hm (p := p+1/2)
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  linarith only [a,b]

theorem weightedUnitPower_sum {ι : Type*} {a b t m : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (ht : 0 < t) (hm : 401 ≤ m) (s : Finset ι) {c p : ι → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hp : ∀ j ∈ s, p j ∈ Icc (-3:ℝ) (3/2)) :
    let f := fun u => gammaWeightRatio a b t u*(∑ j ∈ s, c j*u^(p j))
    UnitIntegrable m f ∧ unitAverage m f ≤ (103/50)*(∑ j ∈ s, c j) := by
  let f (u : ℝ) := gammaWeightRatio a b t u*(∑ j ∈ s, c j*u^(p j))
  let g (j : ι) (u : ℝ) := gammaWeightRatio a b t u*u^(p j)
  let F (j : ι) (v : ℝ) := c j*(density m v*g j (v/m))
  have i (j : ι) (hj : j ∈ s) : IntegrableOn (F j) (Ioi 0) := by
    have I : UnitIntegrable m (g j) := (weightedUnitPower hb hab ht hm (hp j hj)).1
    unfold UnitIntegrable at I
    exact I.const_mul (c j)
  have E (v : ℝ) : density m v*f (v/m) = ∑ j ∈ s, F j v := by
    unfold f
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold F g
    ring
  have J : IntegrableOn (fun v => density m v*f (v/m)) (Ioi 0) := by
    simp_rw [E]
    exact integrable_finsetSum _ i
  refine ⟨J,?_⟩
  change (∫ v in Ioi (0:ℝ), density m v*f (v/m)) ≤ _
  simp_rw [E]
  rw [integral_finsetSum _ i,mul_sum]
  apply sum_le_sum
  intro j hj
  unfold F
  rw [integral_const_mul,mul_comm (103/50:ℝ)]
  exact mul_le_mul_of_nonneg_left (weightedUnitPower hb hab ht hm (hp j hj)).2 (hc j hj)

end GLZ.PositivePhase
