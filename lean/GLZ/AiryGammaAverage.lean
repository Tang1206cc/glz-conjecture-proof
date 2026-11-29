module

public import GLZ.AiryWeightedTaylor
public import GLZ.GammaTurningConcentration
public import GLZ.GammaWeightAverages
public import GLZ.AiryProbeBounds

/-! The linear change of the Airy argument integrates to zero. The quadratic
variation and the change in the positive weight have separate bounds. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Finset GLZ.GammaExpectation GLZ.AirySeries

noncomputable def airyUnitAmplitude (a b t u : ℝ) : ℝ :=
  u^(-1/3:ℝ)*gammaWeightRatio a b t u

theorem airyUnitAmplitude_average {a b t m : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (ht : 0 < t) (hm : 401 ≤ m) :
    UnitIntegrable m (airyUnitAmplitude a b t) ∧
      (24/25:ℝ) ≤ unitAverage m (airyUnitAmplitude a b t) := by
  let p := airyUnitAmplitude a b t
  let f (u : ℝ) := (1/3:ℝ)*((1+u^(-4/3:ℝ))*|u-1|)
  have mp : 0 < m := by linarith
  have ma : 0 < m+0 := by linarith
  have ip : UnitIntegrable m p := by
    have h : UnitIntegrable m (fun u => gammaWeightRatio a b t u*u^(-1/3:ℝ)) :=
      (weightedUnitPower hb hab ht hm (p := -1/3) (by norm_num)).1
    unfold UnitIntegrable at h ⊢
    apply h.congr
    exact Filter.Eventually.of_forall (fun v => by unfold p airyUnitAmplitude; ring)
  have i₁ : UnitIntegrable m (fun _ => (1:ℝ)) := by
    simpa only [Real.rpow_zero] using unitIntegrable_power mp ma
  have E : unitAverage m (fun _ => (1:ℝ)) = 1 := by
    simpa only [Real.rpow_zero] using (unitAverage_power mp ma).trans (unitMoment_zero mp)
  have I : UnitIntegrable m f := (integral_absolute_weight_le hm).1.const_mul (1/3)
  have H := abs_unitAverage_le mp (f := fun u => p u-1) I (fun u hu => by
    exact (unitAmplitude_abs_sub_one_le hu (unitAmplitude_interval hb hab ht hu)).trans_eq (by
      unfold f
      ring))
  rw [unitAverage_sub ip i₁,E] at H
  have U : unitAverage m f ≤ 1/25 := by
    unfold f
    rw [unitAverage_const_mul]
    linarith only [(integral_absolute_weight_le hm).2]
  exact ⟨ip,by linarith only [(abs_le.mp (H.trans U)).1]⟩

private noncomputable def curvatureExponents (j : Fin 8) : ℝ :=
  ![0,0,-4/3,-4/3,-1/3,-5/3,1/6,-7/6] j

private theorem linearWeight_average {a b t m : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (ht : 0 < t) (hm : 401 ≤ m) :
    let p := airyUnitAmplitude a b t
    let f := fun u : ℝ => (2+p u)*(1+u^(-4/3:ℝ))*(u-1)^2
    UnitIntegrable m f ∧ unitAverage m f ≤ (42/5)/m := by
  let p := airyUnitAmplitude a b t
  let f (u : ℝ) := (2+p u)*(1+u^(-4/3:ℝ))*(u-1)^2
  let g (u : ℝ) := ∑ j : Fin 8, u^(curvatureExponents j)*(u-1)^2
  have mp : 0 < m := by linarith
  have q (j : Fin 8) : curvatureExponents j ∈ Icc (-3:ℝ) 2 := by
    fin_cases j <;> norm_num [curvatureExponents]
  have I (j : Fin 8) :
      UnitIntegrable m (fun u : ℝ => u^(curvatureExponents j)*(u-1)^2) :=
    unitIntegrable_centeredSq mp (by linarith only [hm,(q j).1])
  have i (j : Fin 8) (_ : j ∈ Finset.univ) :
      MeasureTheory.IntegrableOn
        (fun v => density m v*((v/m)^(curvatureExponents j)*(v/m-1)^2)) (Ioi 0) := I j
  have ig : UnitIntegrable m g := by
    unfold UnitIntegrable g
    simp_rw [mul_sum]
    exact MeasureTheory.integrable_finsetSum _ i
  have C : ContinuousOn f (Ioi 0) := by
    have P : ContinuousOn p (Ioi 0) :=
      (continuousOn_id.rpow_const (fun _ (hu : 0 < _) => Or.inl hu.ne')).mul
        (continuousOn_gammaWeightRatio (hb.trans_le hab) hb ht)
    exact (continuousOn_const.add P).mul
      (continuousOn_const.add (continuousOn_id.rpow_const (fun _ (hu : 0 < _) => Or.inl hu.ne'))) |>.mul
      ((continuousOn_id.sub continuousOn_const).pow 2)
  have h (u : ℝ) (hu : 0 < u) : |f u| ≤ g u := by
    have pp : 0 ≤ p u := mul_nonneg (Real.rpow_nonneg hu.le _) (gammaWeightRatio_pos a b t u).le
    have X : 0 ≤ 1+u^(-4/3:ℝ) := add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)
    have U : p u ≤ u^(-1/3:ℝ)+u^(1/6:ℝ) :=
      (unitAmplitude_interval hb hab ht hu).2.trans (max_le
        (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
        (le_add_of_nonneg_left (Real.rpow_nonneg hu.le _)))
    unfold f
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith only [pp]) X) (sq_nonneg _))]
    have J : 2+p u ≤ 2+(u^(-1/3:ℝ)+u^(1/6:ℝ)) := by linarith only [U]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right J X)
      (sq_nonneg (u-1))).trans_eq ?_
    unfold g
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,curvatureExponents,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Real.rpow_zero,one_mul,add_zero]
    have L : u^(-1/3:ℝ)*u^(-4/3:ℝ) = u^(-5/3:ℝ) := by rw [← Real.rpow_add hu]; norm_num
    have R : u^(1/6:ℝ)*u^(-4/3:ℝ) = u^(-7/6:ℝ) := by rw [← Real.rpow_add hu]; norm_num
    linear_combination ((u-1)^2)*L+((u-1)^2)*R
  have B : unitAverage m g ≤ (42/5)/m := by
    unfold unitAverage g
    simp_rw [mul_sum]
    rw [MeasureTheory.integral_finsetSum _ i]
    have h := sum_le_sum (s := (univ : Finset (Fin 8)))
      (fun j _ => unitAverage_centeredSq_le hm (q j))
    change _ ≤ (42/5)/m
    refine h.trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  exact ⟨UnitIntegrable.of_bound mp C ig h,
    (le_abs_self _).trans ((abs_unitAverage_le mp ig h).trans B)⟩

private theorem abs_probe_derivative_mul_le {x : ℝ} (hx : 1 ≤ x) (hX : x ≤ 1843/250) :
    |x*deriv airyValue x| ≤ 13 := by
  have x₀ : 0 ≤ x := zero_le_one.trans hx
  have s : Real.sqrt x ≤ 68/25 := (Real.sqrt_le_left (by norm_num)).mpr
    (hX.trans (by norm_num))
  rw [abs_mul,abs_of_nonneg x₀]
  calc
    _ ≤ x*((3/5)*Real.sqrt x) := mul_le_mul_of_nonneg_left (airyValue_deriv_abs_lt hx).le x₀
    _ ≤ (1843/250:ℝ)*((3/5)*(68/25)) := mul_le_mul hX
      (mul_le_mul_of_nonneg_left s (by norm_num)) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

theorem airy_gamma_average {a b t m x : ℝ} (hb : 0 < b) (hab : b ≤ a) (ht : 0 < t)
    (hm : 401 ≤ m) (hx : x ∈ Icc (1:ℝ) (1843/250)) :
    let p := airyUnitAmplitude a b t
    let F := fun u : ℝ => p u*airyValue (x*u^(2/3:ℝ))
    UnitIntegrable m F ∧
      |unitAverage m F-unitAverage m p*airyValue x| ≤ 97/500 := by
  let p := airyUnitAmplitude a b t
  let F (u : ℝ) := p u*airyValue (x*u^(2/3:ℝ))
  let L (u : ℝ) := (2/3:ℝ)*x*deriv airyValue x*(u-1)
  let C (u : ℝ) := airyValue x*p u
  let E (u : ℝ) := F u-C u-L u
  let U (u : ℝ) := max (u^(-1:ℝ)) (u^(5/6:ℝ))*(u-1)^2
  let V (u : ℝ) := (2+p u)*(1+u^(-4/3:ℝ))*(u-1)^2
  let M (u : ℝ) := ((2/15)*x^3)*U u+(|x*deriv airyValue x|/9)*V u
  have mp : 0 < m := by linarith
  have xp : 0 ≤ x := zero_le_one.trans hx.1
  have iC : UnitIntegrable m C := (airyUnitAmplitude_average hb hab ht hm).1.const_mul _
  have iL : UnitIntegrable m L := (integral_unit_centered_one mp).1 |> fun h =>
    (show UnitIntegrable m (fun u => u-1) from h).const_mul _
  have qL : unitAverage m L = 0 := by
    unfold L
    rw [unitAverage_const_mul,show unitAverage m (fun u => u-1) = 0 from
      (integral_unit_centered_one mp).2,mul_zero]
  obtain ⟨iU,qU⟩ : UnitIntegrable m U ∧ unitAverage m U ≤ (6/5)/m :=
    integral_curvature_weight_le hm
  obtain ⟨iV,qV⟩ : UnitIntegrable m V ∧ unitAverage m V ≤ (42/5)/m :=
    linearWeight_average hb hab ht hm
  have iM : UnitIntegrable m M := (iU.const_mul _).add (iV.const_mul _)
  have hE (u : ℝ) (hu : 0 < u) : |E u| ≤ M u := by
    have H := abs_weighted_airyTaylor_le xp hu (unitAmplitude_interval hb hab ht hu)
    have e : E u = p u*airyValue (x*u^(2/3:ℝ))-p u*airyValue x-L u := by
      unfold E F C
      ring
    rw [e]
    exact H.trans_eq (by unfold M U V p airyUnitAmplitude gammaWeightRatio; ring)
  have pC : ContinuousOn p (Ioi 0) :=
    (continuousOn_id.rpow_const (fun _ (hu : 0 < _) => Or.inl hu.ne')).mul
      (continuousOn_gammaWeightRatio (hb.trans_le hab) hb ht)
  have cX : ContinuousOn (fun u : ℝ => x*u^(2/3:ℝ)) (Ioi 0) := by
    fun_prop (disch := intro u (hu : 0 < u); exact hu.ne')
  have cA : Continuous airyValue := continuous_iff_continuousAt.mpr
    (fun z => (airyValue_deriv z).continuousAt)
  have fC : ContinuousOn F (Ioi 0) := pC.mul (cA.comp_continuousOn cX)
  have iE : UnitIntegrable m E := UnitIntegrable.of_bound mp
    ((fC.sub (pC.const_mul (airyValue x))).sub
      ((continuous_id.sub continuous_const).const_mul ((2/3)*x*deriv airyValue x)).continuousOn) iM hE
  have eF : F = fun u => E u+(C u+L u) := by
    funext u
    unfold E
    ring
  have iF : UnitIntegrable m F := by
    rw [eF]
    exact iE.add (iC.add iL)
  have bM : unitAverage m M ≤ 97/500 := by
    unfold M
    rw [unitAverage_add (iU.const_mul _) (iV.const_mul _),unitAverage_const_mul,unitAverage_const_mul]
    have u : (6/5:ℝ)/m ≤ (6/5)/401 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
    have v : (42/5:ℝ)/m ≤ (42/5)/401 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
    have d := abs_probe_derivative_mul_le hx.1 hx.2
    have x₃ := pow_le_pow_left₀ xp hx.2 3
    have p := (mul_le_mul_of_nonneg_left (qU.trans u) (by positivity : 0 ≤ (2/15)*x^3)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x₃ (by norm_num : (0:ℝ) ≤ 2/15))
        (by norm_num : 0 ≤ (6/5:ℝ)/401))
    have q := (mul_le_mul_of_nonneg_left (qV.trans v) (by positivity : 0 ≤ |x*deriv airyValue x| / 9)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right d (by norm_num : (0:ℝ) ≤ 9))
        (by norm_num : 0 ≤ (42/5:ℝ)/401))
    linarith only [p,q]
  refine ⟨iF,?_⟩
  have E₀ : unitAverage m F-unitAverage m p*airyValue x = unitAverage m E := by
    rw [eF,unitAverage_add iE (iC.add iL),unitAverage_add iC iL,qL,add_zero]
    unfold C
    rw [unitAverage_const_mul]
    ring
  rw [E₀]
  exact (abs_unitAverage_le mp iM hE).trans bM

end GLZ.PositivePhase
