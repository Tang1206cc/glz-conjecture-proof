module

public import GLZ.BetaRightHighProjection
public import GLZ.BetaRightGammaBound
public import GLZ.BetaSectorAbsolute
public import GLZ.AiryContourError

/-! The low-radius bounds preserve the small odd-branch amplitude and
fit the inverse-square Gamma envelope. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set GLZ.NegativeClock

noncomputable def rightBetaCommonNormalized (a r : ℝ) (s : ℂ) : ℂ :=
  betaSectorNormalized (betaParameter a r) (((1+a:ℝ):ℂ)*s) rightBetaTimeDirection*
    Complex.exp (rightBetaCommonLog (1+a) s)

theorem norm_rightBetaCommonNormalized_le {a r : ℝ} (ha : 1 ≤ a)
    (hg : betaParameter a r ∈ Icc (0:ℝ) 1) {s : ℂ} (si : 0 < s.im)
    (sr : -(42/100)*‖s‖ ≤ s.re)
    (hp : (2/5)*‖((1+a:ℝ):ℂ)*s‖ ≤ ((((1+a:ℝ):ℂ)*s)*rightBetaTimeDirection).re) :
    ‖rightBetaCommonNormalized a r s‖ ≤ 2400*(1+(Real.sqrt ‖s‖)⁻¹) := by
  let B := (1+a:ℝ)
  let ζ := (B:ℂ)*s
  have Bp : 0 < B := by unfold B; linarith only [ha]
  have bn : 1 ≤ B := by unfold B; linarith only [ha]
  have sp : 0 < ‖s‖ := si.trans_le (im_le_norm s)
  have sn : s ≠ 0 := norm_pos_iff.mp sp
  have p : ‖s‖ ≤ ‖ζ‖ := by
    unfold ζ
    rw [norm_mul,norm_real,Real.norm_of_nonneg Bp.le]
    exact le_mul_of_one_le_left sp.le bn
  have M := norm_betaSectorNormalized_le hg rightBetaTimeDirection_mem norm_rightBetaTimeDirection
    (mul_ne_zero (ofReal_ne_zero.mpr Bp.ne') sn) hp
  have K : (Real.sqrt ‖ζ‖)⁻¹ ≤ (Real.sqrt ‖s‖)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr sp) (Real.sqrt_le_sqrt p)
  have C := norm_exp_rightBetaCommonLog_le Bp si sr
  unfold rightBetaCommonNormalized
  rw [norm_mul]
  have e := M.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl K) (by norm_num : (0:ℝ) ≤ 600))
  exact (mul_le_mul e C (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem norm_rightBetaCommonNormalized_ray {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaCommonNormalized a r (leftBetaRay (-clock a r) t)‖ ≤ 2400*(1+(Real.sqrt t)⁻¹) := by
  obtain ⟨si,sr⟩ := rightBeta_ray_binet hc ht (B := 1) one_pos
  simp only [ofReal_one,one_mul] at si sr
  have b : 0 < 1+a := by linarith only [ha]
  have p := (rightBeta_ray_projection hc ht b).1
  have q := norm_rightBetaCommonNormalized_le ha (rightBeta_parameter_mem ha hr hc) si sr
    ((mul_le_mul_of_nonneg_right (by norm_num : (2/5:ℝ) ≤ 46/100) (norm_nonneg _)).trans p)
  rwa [norm_leftBetaRay ht.le] at q

private theorem rightBeta_inverse_product {t : ℝ} (ht : 0 < t) :
    (1+(Real.sqrt t)⁻¹)*(1+t⁻¹) ≤ 4*(1+t^(-2:ℝ)) := by
  by_cases h : t ≤ 1
  · have invt : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨ht,h⟩
    have S : t ≤ Real.sqrt t := (Real.le_sqrt ht.le ht.le).mpr
      (by simpa only [pow_two] using mul_le_of_le_one_right ht.le h)
    have b : (Real.sqrt t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht S
    have u : 1+(Real.sqrt t)⁻¹ ≤ 2*t⁻¹ := by linarith only [invt,b]
    have v : 1+t⁻¹ ≤ 2*t⁻¹ := by linarith only [invt]
    have q := mul_le_mul u v (by positivity) (by positivity)
    rw [Real.rpow_neg ht.le,Real.rpow_two,← inv_pow]
    nlinarith only [q]
  · have L := le_of_not_ge h
    have X : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt L)
    have Y : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ L
    have Q : (1+(Real.sqrt t)⁻¹)*(1+t⁻¹) ≤ 2*2 :=
      mul_le_mul (by linarith only [X]) (by linarith only [Y]) (by positivity) (by norm_num)
    have Z := Real.rpow_nonneg ht.le (-2:ℝ)
    linarith only [Q,Z]

theorem norm_rightBeta_fast_radial_le {a r t : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaFastNormalized a r t*rightBetaPeriodicDamping 1 (leftBetaRay (-clock a r) t)‖ ≤
      38400*(1+t^(-2:ℝ)) := by
  let s := leftBetaRay (-clock a r) t
  let M := rightBetaCommonNormalized a r s
  have F : rightBetaFastNormalized a r t = M*Complex.exp (rightBetaLog a s) := by
    unfold rightBetaFastNormalized M rightBetaCommonNormalized
    dsimp only
    rw [Complex.exp_add]
    ring
  rw [F,norm_mul,norm_mul]
  have C := norm_rightBetaCommonNormalized_ray ha hr hc ht
  have L := norm_exp_rightBetaLog_fast_le ha hc ht
  have P := norm_rightBetaDamping_ray (b := 1) le_rfl hc ht
  have E := mul_le_mul (mul_le_mul C L (norm_nonneg _) (by positivity)) P (norm_nonneg _) (by positivity)
  apply E.trans
  have T := mul_le_mul_of_nonneg_left (rightBeta_inverse_product ht) (show (0:ℝ) ≤ 9600 by norm_num)
  nlinarith only [T]

private theorem rightBeta_pair_unweighted_eq {a r t : ℝ} (ε : ℂ) :
    let s := leftBetaRay (-clock a r) t
    let L := rightBetaLog a s
    let Z := rightBetaGap a r t
    rightBetaProjectionAmplitude a r t ε =
      rightBetaCommonNormalized a r s*(Complex.exp L*rightBetaPeriodicDamping 1 s+
        ε*Complex.exp (-L)*Complex.exp (-Z)*rightBetaPeriodicDamping a s) := by
  let s := leftBetaRay (-clock a r) t
  let L := rightBetaLog a s
  let Z := rightBetaGap a r t
  let K := rightBetaCommonLog (1+a) s
  let F := betaSectorNormalized (betaParameter a r) (((1+a:ℝ):ℂ)*s) rightBetaTimeDirection
  let G := rightBetaPeriodicDamping 1 s
  let H := rightBetaPeriodicDamping a s
  have e : Complex.exp L*Complex.exp (-(Z+2*L)) = Complex.exp (-L)*Complex.exp (-Z) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  change (F*Complex.exp (L+K))*(G+ε*Complex.exp (-(Z+2*L))*H) =
    (F*Complex.exp K)*(Complex.exp L*G+ε*Complex.exp (-L)*Complex.exp (-Z)*H)
  rw [Complex.exp_add]
  linear_combination F*Complex.exp K*ε*H*e

theorem norm_rightBeta_coupled_even_radial_le {a r t : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    ‖rightBetaProjectionAmplitude a r t 1‖ ≤ 76800*(1+t^(-2:ℝ)) := by
  let s := leftBetaRay (-clock a r) t
  let Z := rightBetaGap a r t
  let L := rightBetaLog a s
  have C := norm_rightBetaCommonNormalized_ray ha.le hr hc ht
  have ⟨_,_,M,N⟩ := norm_exp_rightBetaLog_small_le ha.le ha₂ hc ht
  have b := (rightBeta_principal_frequency ha ha₂ hr hc ht).1
  have z : 0 ≤ Z.re := (by positivity : 0 ≤ 2*(a-1)*t).trans b
  have B : ‖Complex.exp (-Z)‖ ≤ 1 := by
    rw [norm_exp,neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr z
  rw [rightBeta_pair_unweighted_eq 1,one_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul,norm_mul,norm_mul]
  have U := mul_le_mul M (norm_rightBetaDamping_ray (b := 1) le_rfl hc ht) (norm_nonneg _) (by norm_num)
  have V := mul_le_mul (mul_le_mul N B (norm_nonneg _) (by norm_num))
    (norm_rightBetaDamping_ray ha.le hc ht) (norm_nonneg _) (by norm_num)
  have K := mul_le_mul C (add_le_add U V) (by positivity) (by positivity)
  apply K.trans
  have H := mul_le_mul_of_nonneg_left (rightBeta_inverse_product ht) (show (0:ℝ) ≤ 19200 by norm_num)
  nlinarith only [H]

private theorem rightBeta_low_odd_envelope {t d m : ℝ} (tp : 0 < t) (dp : 0 ≤ d)
    (mp : 1 ≤ m) (tm : t ≤ m) :
    let U := 1+t⁻¹
    let V := 1+(Real.sqrt t)⁻¹
    2400*V*((16*d+48*d*t)*U+64*d*t*U^2) ≤ 2000000*d*(m+1)*(1+t^(-2:ℝ)) := by
  let U := 1+t⁻¹
  let V := 1+(Real.sqrt t)⁻¹
  let P := (16*d+48*d*t)*U+64*d*t*U^2
  have pp : 0 ≤ P := by unfold P U; positivity
  have up : 0 ≤ U := by unfold U; positivity
  have vp : 0 ≤ V := by unfold V; positivity
  have m₁ : 1 ≤ m+1 := by linarith only [mp]
  change 2400*V*P ≤ _
  rcases le_or_gt t 1 with h | h
  · have invt : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨tp,h⟩
    have H : t ≤ Real.sqrt t := (Real.le_sqrt tp.le tp.le).mpr
      (by simpa only [pow_two] using mul_le_of_le_one_right tp.le h)
    have E : (Real.sqrt t)⁻¹ ≤ t⁻¹ := inv_anti₀ tp H
    have U₁ : U ≤ 2*t⁻¹ := by unfold U; linarith only [invt]
    have V₁ : V ≤ 2*t⁻¹ := by unfold V; linarith only [invt,E]
    have V₂ : t*U^2 ≤ 4*t⁻¹ := by
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ up U₁ 2) tp.le).trans_eq
      field_simp [tp.ne'] <;> ring
    have P₁ : P ≤ 384*d*t⁻¹ := by
      unfold P
      have a : 16*d+48*d*t ≤ 64*d := by
        nlinarith only [mul_le_mul_of_nonneg_left h dp]
      have B := mul_le_mul a U₁ up (by positivity)
      have C := mul_le_mul_of_nonneg_left V₂ (show 0 ≤ 64*d by positivity)
      nlinarith only [B,C]
    have E := mul_le_mul (mul_le_mul_of_nonneg_left V₁ (show (0:ℝ) ≤ 2400 by norm_num)) P₁ pp (by positivity)
    apply E.trans
    rw [Real.rpow_neg tp.le,Real.rpow_two,← inv_pow]
    have H := mul_le_mul_of_nonneg_left m₁ (show 0 ≤ d*(1+t⁻¹^2) by positivity)
    nlinarith only [H,mul_nonneg dp (sq_nonneg t⁻¹),dp]
  · have H := h.le
    have U₁ : U ≤ 2 := by unfold U; linarith only [inv_le_one_of_one_le₀ H]
    have V₁ : V ≤ 2 := by
      unfold V
      have h : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt H
      linarith only [inv_le_one_of_one_le₀ h]
    have P₁ : P ≤ 384*d*(m+1) := by
      unfold P
      have B := mul_le_mul_of_nonneg_left U₁ (show 0 ≤ 16*d+48*d*t by positivity)
      have C := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ up U₁ 2) (show 0 ≤ 64*d*t by positivity)
      nlinarith only [B,C,mul_le_mul_of_nonneg_left tm dp,dp,mul_nonneg dp (zero_le_one.trans mp)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left V₁ (show (0:ℝ) ≤ 2400 by norm_num)) P₁ pp (by norm_num)).trans
    nlinarith only [mul_nonneg (show 0 ≤ d*(m+1) by positivity) (Real.rpow_nonneg tp.le (-2:ℝ)),
      show 0 ≤ d*(m+1) by positivity]

theorem norm_rightBeta_coupled_odd_radial_le {a r t m : ℝ} (ha : 1 < a) (ha₂ : a ≤ 2)
    (hr : 0 < r) (hc : clock a r ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hm : 1 ≤ m) (tm : t ≤ m) :
    ‖rightBetaProjectionAmplitude a r t (-1)‖ ≤ 2000000*(a-1)*(m+1)*(1+t^(-2:ℝ)) := by
  let s := leftBetaRay (-clock a r) t
  let L := rightBetaLog a s
  let Z := rightBetaGap a r t
  let G := rightBetaPeriodicDamping 1 s
  let H := rightBetaPeriodicDamping a s
  let d := a-1
  let P := Complex.exp L
  let Q := Complex.exp (-L)
  let E := Complex.exp (-Z)
  let U := 1+t⁻¹
  have dp : 0 ≤ d := sub_nonneg.mpr ha.le
  have up : 0 ≤ U := by unfold U; positivity
  have ⟨l₁,l₂,_,q₁⟩ := norm_exp_rightBetaLog_small_le ha.le ha₂ hc ht
  change ‖Q‖ ≤ 4 at q₁
  have l := (norm_rightBetaLog_small_scale ha.le hc ht).2
  have L₁ : ‖P-Q‖ ≤ 16*d := by
    have F := PositivePhase.norm_exp_sub_exp_le l₁ l₂
    rw [show L-(-L) = 2*L by ring,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at F
    apply F.trans
    have e : Real.exp (2*Real.log a) ≤ 4 := by
      rw [show (2:ℝ)*Real.log a = Real.log a+Real.log a by ring,Real.exp_add,
        Real.exp_log (zero_lt_one.trans ha),← pow_two]
      exact (pow_le_pow_left₀ (zero_lt_one.trans ha).le ha₂ 2).trans_eq (by norm_num)
    exact (mul_le_mul e (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity) (by norm_num)).trans_eq
      (by unfold d; ring)
  have z : 0 ≤ Z.re := (by positivity : 0 ≤ 2*(a-1)*t).trans (rightBeta_principal_frequency ha ha₂ hr hc ht).1
  have e₁ : ‖E‖ ≤ 1 := by unfold E; rw [norm_exp,neg_re,Real.exp_le_one_iff]; exact neg_nonpos.mpr z
  have e₂ : ‖1-E‖ ≤ 12*d*t :=
    ((norm_one_sub_exp_neg_le z).trans (min_le_right _ _)).trans
      ((mul_le_mul_of_nonneg_left (norm_rightBetaGap_le ha ha₂ hr hc ht) (by norm_num)).trans_eq
        (by unfold d; ring))
  have g : ‖G‖ ≤ U := norm_rightBetaDamping_ray le_rfl hc ht
  have h : ‖G-H‖ ≤ 16*d*t*U^2 := by
    rw [norm_sub_rev]
    apply (norm_rightBetaDamping_difference_ray ha hc ht).trans
    have l := Real.exp_le_one_iff.mpr (show -5*t ≤ 0 by linarith only [ht])
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul l (min_le_right _ _) (by positivity) (by norm_num)) (sq_nonneg U)).trans_eq
      (by unfold d; ring)
  have F : ‖P*G-Q*E*H‖ ≤ (16*d+48*d*t)*U+64*d*t*U^2 := by
    rw [show P*G-Q*E*H = (P-Q)*G+Q*((1-E)*G+E*(G-H)) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have p := mul_le_mul L₁ g (norm_nonneg _) (by positivity)
    have v : ‖(1-E)*G+E*(G-H)‖ ≤ (12*d*t)*U+16*d*t*U^2 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul e₂ g (norm_nonneg _) (by positivity))
        ((mul_le_mul e₁ h (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    exact (add_le_add p (mul_le_mul q₁ v (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  rw [rightBeta_pair_unweighted_eq (-1)]
  simp only [neg_mul,one_mul,← sub_eq_add_neg]
  change ‖rightBetaCommonNormalized a r s*(P*G-Q*E*H)‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul (norm_rightBetaCommonNormalized_ray ha.le hr hc ht) F (norm_nonneg _) (by positivity)).trans
  exact rightBeta_low_odd_envelope ht dp hm tm

end GLZ.WaveNodes
