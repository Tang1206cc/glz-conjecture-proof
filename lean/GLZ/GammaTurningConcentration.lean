module

public import GLZ.GammaUnitAverage

/-! Concentration estimates for the turning-point weight and the
quadratic Airy variation. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set

theorem integral_absolute_weight_le {m : ℝ} (hm : 401 ≤ m) :
    let f := fun u : ℝ => (1+u^(-4/3:ℝ))*|u-1|
    UnitIntegrable m f ∧ unitAverage m f ≤ 3/25 := by
  let f (u : ℝ) := (1+u^(-4/3:ℝ))*|u-1|
  let a (u : ℝ) := u^(0:ℝ)
  let b (u : ℝ) := u^(-4/3:ℝ)
  let A (u : ℝ) := u^(0:ℝ)*(u-1)^2
  let B (u : ℝ) := u^(-4/3:ℝ)*(u-1)^2
  let g (u : ℝ) := 10*(A u+B u)+(1/40)*(a u+b u)
  have mp : 0 < m := by linarith
  have ma : 0 < m+0 := by linarith
  have mb : 0 < m+(-4/3) := by linarith
  have iA : UnitIntegrable m A := unitIntegrable_centeredSq mp ma
  have iB : UnitIntegrable m B := unitIntegrable_centeredSq mp mb
  have ia : UnitIntegrable m a := unitIntegrable_power mp ma
  have ib : UnitIntegrable m b := unitIntegrable_power mp mb
  have ig : UnitIntegrable m g := ((iA.add iB).const_mul 10).add ((ia.add ib).const_mul (1/40))
  have ff (u : ℝ) (hu : 0 < u) : |f u| ≤ g u := by
    have p : 0 ≤ 1+u^(-4/3:ℝ) := add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)
    unfold f
    rw [abs_mul,abs_of_nonneg p,abs_abs]
    have H := abs_le_quadratic (x := u-1) (show (0:ℝ) < 20 by norm_num)
    exact (mul_le_mul_of_nonneg_left H p).trans_eq (by
      unfold g A B a b
      rw [Real.rpow_zero]
      ring)
  have c : ContinuousOn f (Ioi (0:ℝ)) := by
    unfold f
    fun_prop (disch := intro u (hu : 0 < u); exact hu.ne')
  have if₀ := UnitIntegrable.of_bound mp c ig ff
  refine ⟨if₀,(le_abs_self _).trans ((abs_unitAverage_le mp ig ff).trans ?_)⟩
  unfold g
  rw [unitAverage_add ((iA.add iB).const_mul 10) ((ia.add ib).const_mul (1/40)),
    unitAverage_const_mul,unitAverage_const_mul,unitAverage_add iA iB,unitAverage_add ia ib]
  have qA : unitAverage m A ≤ (21/20)/m :=
    unitAverage_centeredSq_le hm (show (0:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num)
  have qB : unitAverage m B ≤ (21/20)/m :=
    unitAverage_centeredSq_le hm (show (-4/3:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num)
  have Ra : unitAverage m a = 1 := (unitAverage_power mp ma).trans (unitMoment_zero mp)
  have Rb : unitAverage m b ≤ 103/100 := (unitAverage_power mp mb).le.trans
    (unitMoment_le_103_extended hm (show (-4/3:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num))
  have h : (21/20:ℝ)/m ≤ (21/20)/401 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
  linarith only [qA.trans h,qB.trans h,Ra,Rb]

private theorem maximum_power_le {u : ℝ} (hu : 0 < u) :
    max (u^(-1:ℝ)) (u^(5/6:ℝ)) ≤ 1+(1+u^(-1:ℝ))*|u-1| := by
  by_cases h : 1 ≤ u
  · have a : u^(-1:ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one h (by norm_num : (-1:ℝ) ≤ 0)
    have b : u^(5/6:ℝ) ≤ u := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h (by norm_num : (5/6:ℝ) ≤ 1)
    apply (max_le (a.trans h) b).trans
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_nonneg (Real.rpow_nonneg hu.le (-1)) (sub_nonneg.mpr h)]
  · have e : u ≤ 1 := (lt_of_not_ge h).le
    have a : 1 ≤ u^(-1:ℝ) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos hu e (by norm_num : (-1:ℝ) ≤ 0)
    have b : u^(5/6:ℝ) ≤ 1 := Real.rpow_le_one hu.le e (by norm_num)
    apply (max_le le_rfl (b.trans a)).trans
    rw [abs_of_nonpos (sub_nonpos.mpr e),Real.rpow_neg_one]
    have Z : u⁻¹ = 1+u⁻¹*(-(u-1)) := by field_simp [hu.ne'] <;> ring
    linarith only [Z,sub_nonneg.mpr e]

theorem integral_curvature_weight_le {m : ℝ} (hm : 401 ≤ m) :
    let f := fun u : ℝ => max (u^(-1:ℝ)) (u^(5/6:ℝ))*(u-1)^2
    UnitIntegrable m f ∧ unitAverage m f ≤ (6/5)/m := by
  let f (u : ℝ) := max (u^(-1:ℝ)) (u^(5/6:ℝ))*(u-1)^2
  let A (u : ℝ) := u^(0:ℝ)*(u-1)^2
  let B (u : ℝ) := u^(-1:ℝ)*(u-1)^2
  let X (u : ℝ) := u^(0:ℝ)*(u-1)^4
  let Y (u : ℝ) := u^(-1:ℝ)*(u-1)^4
  let g (u : ℝ) := A u+6*(X u+Y u)+(1/24)*(A u+B u)
  have mp : 0 < m := by linarith
  have ma : 0 < m+0 := by linarith
  have mb : 0 < m+(-1) := by linarith
  have iA : UnitIntegrable m A := unitIntegrable_centeredSq mp ma
  have iB : UnitIntegrable m B := unitIntegrable_centeredSq mp mb
  have iX : UnitIntegrable m X := unitIntegrable_centeredFourth mp ma
  have iY : UnitIntegrable m Y := unitIntegrable_centeredFourth mp mb
  have ig : UnitIntegrable m g := (iA.add ((iX.add iY).const_mul 6)).add
    ((iA.add iB).const_mul (1/24))
  have ff (u : ℝ) (hu : 0 < u) : |f u| ≤ g u := by
    have p : 0 ≤ 1+u^(-1:ℝ) := add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)
    have q : 0 ≤ max (u^(-1:ℝ)) (u^(5/6:ℝ)) :=
      (Real.rpow_nonneg hu.le _).trans (le_max_left _ _)
    unfold f
    rw [abs_of_nonneg (mul_nonneg q (sq_nonneg _))]
    have H := abs_le_quadratic (x := u-1) (show (0:ℝ) < 12 by norm_num)
    calc
      _ ≤ (1+(1+u^(-1:ℝ))*|u-1|)*(u-1)^2 :=
        mul_le_mul_of_nonneg_right (maximum_power_le hu) (sq_nonneg _)
      _ ≤ (1+(1+u^(-1:ℝ))*((12*(u-1)^2+1/12)/2))*(u-1)^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left H p]) (sq_nonneg _)
      _ = _ := by unfold g A B X Y; rw [Real.rpow_zero]; ring
  have c : ContinuousOn f (Ioi (0:ℝ)) := by
    unfold f
    fun_prop (disch := intro u (hu : 0 < u); exact hu.ne')
  refine ⟨UnitIntegrable.of_bound mp c ig ff,
    (le_abs_self _).trans ((abs_unitAverage_le mp ig ff).trans ?_)⟩
  unfold g
  rw [unitAverage_add (iA.add ((iX.add iY).const_mul 6)) ((iA.add iB).const_mul (1/24)),
    unitAverage_add iA ((iX.add iY).const_mul 6),unitAverage_const_mul,unitAverage_const_mul,
    unitAverage_add iX iY,unitAverage_add iA iB]
  have va : unitAverage m A = 1/m := by
    simpa only [unitAverage,A,Real.rpow_zero,one_mul] using integral_unit_variance mp
  have vA : unitAverage m A ≤ (21/20)/m :=
    unitAverage_centeredSq_le hm (show (0:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num)
  have vB : unitAverage m B ≤ (21/20)/m :=
    unitAverage_centeredSq_le hm (show (-1:ℝ) ∈ Icc (-3:ℝ) 2 by norm_num)
  have vX : unitAverage m X ≤ (31/10)/m^2 := by
    simpa only [unitAverage,X,Real.rpow_zero,one_mul] using integral_unit_centered_four_zero_le hm
  have vY : unitAverage m Y ≤ (31/10)/m^2 := by
    simpa only [unitAverage,Y,← mul_assoc] using integral_unit_centered_four_neg_one_le hm
  have sy : (31/10:ℝ)/m^2 ≤ ((31/10)/401)/m := by
    rw [pow_two,← div_div]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm) mp.le
  have E : (1:ℝ)/m+6*(((31/10)/401)/m+((31/10)/401)/m)+(1/24)*((21/20)/m+(21/20)/m) ≤ (6/5)/m := by
    repeat rw [div_eq_mul_inv]
    have h := inv_nonneg.mpr mp.le
    linarith only [h]
  linarith only [va,vA,vB,vX.trans sy,vY.trans sy,E]

end GLZ.GammaExpectation
