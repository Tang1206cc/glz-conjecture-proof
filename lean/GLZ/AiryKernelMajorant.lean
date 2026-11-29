module

public import GLZ.AiryGaussianIntegralBound
public import GLZ.AiryGaussianScale
public import GLZ.GammaWeightAverages

/-! The radial average of the pointwise Airy contour error is bounded
by a finite sum of fractional Gamma moments. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Finset GLZ.GammaExpectation

noncomputable def gaussianUnitSum (d : ℕ) (B u : ℝ) : ℝ :=
  ∑ k ∈ range (d+1), unitGaussianCoefficient d k B*u^((1-(k:ℝ))/2)

noncomputable def normalizedTurningMajorant (γ B u : ℝ) : ℝ :=
  ((11/10)*(γ^2*B^6/360))*u+
    (Real.sqrt 2/60)*(γ^2*gaussianUnitSum 5 B u+(4/5)*γ^4*gaussianUnitSum 7 B u)+
    (3*γ^2)*u^(-1:ℝ)

theorem normalizedTurningContourError_le {ν B γ u : ℝ} (hν : 9/10 ≤ ν)
    (hg : 0 < γ) (hB : 0 < B) (hu : 0 < u) (hβ : γ*B ≤ 17/50) :
    turningContourError ν (γ*B) (u/γ^3)/γ ≤ normalizedTurningMajorant γ B u := by
  let β := γ*B
  let t := u/γ^3
  let q := (6/5:ℝ)*β*t
  have bp : 0 < β := mul_pos hg hB
  have tp : 0 < t := div_pos hu (pow_pos hg _)
  have h := turningContourError_gaussian_bound hν ⟨bp,hβ⟩ tp
  change turningContourError ν β t/γ ≤ _
  refine (div_le_div_of_nonneg_right h hg.le).trans ?_
  have e₀ : ((11/10)*(t*β^6/360))/γ = ((11/10)*(γ^2*B^6/360))*u := by
    unfold t β
    field_simp [hg.ne'] <;> ring
  have eT : (3/t)/γ = (3*γ^2)*u^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    unfold t
    field_simp [hg.ne',hu.ne'] <;> ring
  have a (d : ℕ) (hd : 3 ≤ d) :
      (t/γ)*gaussianPolynomialMoment d β q ≤ γ^(d-3)*gaussianUnitSum d B u :=
    scaled_gaussianPolynomial_le hB hu hg hd
  have a₅ := a 5 (by decide)
  have a₇ := a 7 (by decide)
  norm_num only [show 5-3 = (2:ℕ) by decide,show 7-3 = (4:ℕ) by decide] at a₅ a₇
  change ((11/10)*(t*β^6/360)+(Real.sqrt 2*t/60)*
    (gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q)+3/t)/γ ≤ _
  rw [add_div,add_div,e₀,eT,show
      (Real.sqrt 2*t/60*(gaussianPolynomialMoment 5 β q+(4/5)*gaussianPolynomialMoment 7 β q))/γ =
      (Real.sqrt 2/60)*((t/γ)*gaussianPolynomialMoment 5 β q+
        (4/5)*((t/γ)*gaussianPolynomialMoment 7 β q)) by ring]
  unfold normalizedTurningMajorant
  have S := mul_le_mul_of_nonneg_left
    (add_le_add a₅ (mul_le_mul_of_nonneg_left a₇ (by norm_num : (0:ℝ) ≤ 4/5)))
    (by positivity : 0 ≤ Real.sqrt 2/60)
  linarith only [S]

theorem weighted_normalizedTurningMajorant_le {a b t m γ B : ℝ} (hb : 0 < b) (hab : b ≤ a)
    (ht : 0 < t) (hm : 401 ≤ m) (hg : 0 < γ) (hgU : γ ≤ 61/500)
    (hB : B ∈ Icc (9/5:ℝ) (137/50)) :
    let F := fun u => gammaWeightRatio a b t u*normalizedTurningMajorant γ B u
    UnitIntegrable m F ∧ unitAverage m F ≤ 329/1000 := by
  let w := gammaWeightRatio a b t
  let V (u : ℝ) := w u*u^(1:ℝ)
  let G (d : ℕ) (u : ℝ) := w u*gaussianUnitSum d B u
  let T (u : ℝ) := w u*u^(-1:ℝ)
  let v := (11/10:ℝ)*(γ^2*B^6/360)
  let g₅ := (Real.sqrt 2/60)*γ^2
  let g₇ := (Real.sqrt 2/60)*(4/5)*γ^4
  let z := 3*γ^2
  have Bp : 0 < B := (by norm_num : (0:ℝ) < 9/5).trans_le hB.1
  obtain ⟨iv,Iv⟩ : UnitIntegrable m V ∧ unitAverage m V ≤ 103/50 :=
    weightedUnitPower hb hab ht hm (show (1:ℝ) ∈ Icc (-3:ℝ) (3/2) by norm_num)
  obtain ⟨it,It⟩ : UnitIntegrable m T ∧ unitAverage m T ≤ 103/50 :=
    weightedUnitPower hb hab ht hm (show (-1:ℝ) ∈ Icc (-3:ℝ) (3/2) by norm_num)
  have Gsum (d : ℕ) (hd : d ≤ 7) :
      UnitIntegrable m (G d) ∧
        unitAverage m (G d) ≤ (103/50)*(∑ k ∈ range (d+1), unitGaussianCoefficient d k B) := by
    apply weightedUnitPower_sum hb hab ht hm
    · intro k _
      unfold unitGaussianCoefficient
      positivity
    · intro k hk
      have K : (k:ℝ) ≤ 7 := by exact_mod_cast (show k ≤ 7 from
        (Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hd)
      have K₀ := Nat.cast_nonneg (α := ℝ) k
      constructor <;> linarith only [K,K₀]
  have G₅ := Gsum 5 (by decide)
  have G₇ := Gsum 7 (by decide)
  have I5 : unitAverage m (G 5) ≤ (103/50)*225 :=
    G₅.2.trans (mul_le_mul_of_nonneg_left (sum_unitGaussian_five_le hB) (by norm_num))
  have I7 : unitAverage m (G 7) ≤ (103/50)*2750 :=
    G₇.2.trans (mul_le_mul_of_nonneg_left (sum_unitGaussian_seven_le hB) (by norm_num))
  let F (u : ℝ) := v*V u+g₅*G 5 u+g₇*G 7 u+z*T u
  have FE : (fun u => w u*normalizedTurningMajorant γ B u) = F := by
    funext u
    unfold F V G T normalizedTurningMajorant v g₅ g₇ z
    rw [Real.rpow_one]
    ring
  have jv : UnitIntegrable m (fun u => v*V u) := iv.const_mul v
  have j5 : UnitIntegrable m (fun u => g₅*G 5 u) := G₅.1.const_mul g₅
  have j7 : UnitIntegrable m (fun u => g₇*G 7 u) := G₇.1.const_mul g₇
  have jt : UnitIntegrable m (fun u => z*T u) := it.const_mul z
  change UnitIntegrable m (fun u => w u*normalizedTurningMajorant γ B u) ∧
    unitAverage m (fun u => w u*normalizedTurningMajorant γ B u) ≤ _
  rw [FE]
  refine ⟨((jv.add j5).add j7).add jt,?_⟩
  unfold F
  rw [unitAverage_add ((jv.add j5).add j7) jt,unitAverage_add (jv.add j5) j7,
    unitAverage_add jv j5,unitAverage_const_mul,unitAverage_const_mul,
    unitAverage_const_mul,unitAverage_const_mul]
  have q₂ := pow_le_pow_left₀ hg.le hgU 2
  have q₄ := pow_le_pow_left₀ hg.le hgU 4
  have b₆ := pow_le_pow_left₀ Bp.le hB.2 6
  have s := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 283/200)).mpr
    (by norm_num : (2:ℝ) ≤ (283/200)^2)
  have vU : v ≤ (11/10)*((61/500:ℝ)^2*(137/50:ℝ)^6/360) := by
    have E := mul_le_mul q₂ b₆ (pow_nonneg Bp.le _) (by norm_num)
    have H := mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ (11/10)/360)
    unfold v
    linarith only [H]
  have g5U : g₅ ≤ (283/200:ℝ)/60*(61/500)^2 := by
    unfold g₅
    exact mul_le_mul (div_le_div_of_nonneg_right s (by norm_num)) q₂ (sq_nonneg γ) (by norm_num)
  have g7U : g₇ ≤ (283/200:ℝ)/60*(4/5)*(61/500)^4 := by
    unfold g₇
    apply mul_le_mul _ q₄ (pow_nonneg hg.le _) (by norm_num)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right s (by norm_num)) (by norm_num)
  have zU : z ≤ 3*(61/500:ℝ)^2 := mul_le_mul_of_nonneg_left q₂ (by norm_num)
  have V := (mul_le_mul_of_nonneg_left Iv (by unfold v; positivity)).trans
    (mul_le_mul_of_nonneg_right vU (by norm_num))
  have A := (mul_le_mul_of_nonneg_left I5 (by unfold g₅; positivity)).trans
    (mul_le_mul_of_nonneg_right g5U (by norm_num))
  have B₀ := (mul_le_mul_of_nonneg_left I7 (by unfold g₇; positivity)).trans
    (mul_le_mul_of_nonneg_right g7U (by norm_num))
  have T₀ := (mul_le_mul_of_nonneg_left It (by unfold z; positivity)).trans
    (mul_le_mul_of_nonneg_right zU (by norm_num))
  linarith only [V,A,B₀,T₀]

end GLZ.PositivePhase
