module

public import GLZ.ExteriorCoefficients
public import GLZ.TaylorParity

/-! The reflected inverse series sums to an exact double Gamma integral
where its Taylor terms have a common integrable majorant. -/

@[expose] public section

namespace GLZ.ExteriorGamma

open Complex Filter MeasureTheory Metric Set
open scoped Topology

noncomputable def exteriorArgument (ζ : ℂ) (p : ℝ×ℝ) : ℂ :=
  ζ*((Real.sqrt p.1*Real.sqrt p.2 : ℝ):ℂ)

noncomputable def exteriorIntegral (a : ℝ) (d e : ℕ) (ζ : ℂ) : ℂ :=
  ∫ p, (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument ζ p)^e*
    ((doubleKernel (a-1) (1-a⁻¹) p.1 p.2 (exteriorArgument ζ p)+
      (-1:ℂ)^e*doubleKernel (a-1) (1-a⁻¹) p.1 p.2 (-exteriorArgument ζ p))/2)
      ∂positiveVolume.prod positiveVolume

private noncomputable def majorWeight (d e : ℕ) (D t : ℝ) : ℝ :=
  t^d*(Real.sqrt t)^e*Real.exp (-D*t)

private theorem integrable_majorWeight (d e : ℕ) {D : ℝ} (hD : 0 < D) :
    Integrable (majorWeight d e D) positiveVolume := by
  have h := GLZ.GammaLaplace.gamma_majorant (m := (d:ℝ)+(1/2)*(e:ℝ)+1) (by positivity) hD
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t (ht : 0 < t)
  simp only [add_sub_cancel_right,Real.rpow_add ht,Real.rpow_natCast,
    Real.rpow_mul_natCast ht.le,← Real.sqrt_eq_rpow,majorWeight]

private theorem argument_norm (ζ : ℂ) (p : ℝ×ℝ) :
    ‖exteriorArgument ζ p‖ = ‖ζ‖*(Real.sqrt p.1*Real.sqrt p.2) := by
  rw [exteriorArgument,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem exchange_exterior {a : ℝ} (ha : 1 < a) (d : ℕ) {e : ℕ} (he : e ≤ 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hq : kernelRate (a-1) (1-a⁻¹) (2*‖ζ‖) < 1) :
    HasSum (fun k => ∫ p, (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument ζ p)^(2*(k+e))*
        taylorCoeffZero (doubleKernel (a-1) (1-a⁻¹) p.1 p.2) (2*k+e)
        ∂positiveVolume.prod positiveVolume)
      (exteriorIntegral a d e ζ) := by
  let A := a-1
  let B := 1-a⁻¹
  let s := 2*‖ζ‖
  let q := kernelRate A B s
  let μ := positiveVolume.prod positiveVolume
  let K (p : ℝ×ℝ) (z : ℂ) := doubleKernel A B p.1 p.2 z
  let ξ := exteriorArgument ζ
  let W (p : ℝ×ℝ) := nodeWeight d p.1*nodeWeight d p.2
  let C (p : ℝ×ℝ) (k : ℕ) := taylorCoeffZero (K p) (2*k+e)
  have Ap : 0 < A := by dsimp [A]; linarith
  have Bp : 0 < B := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have zp : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have sp : 0 < s := by dsimp [s]; positivity
  obtain ⟨D,Dp,Dg⟩ := doubleKernel_circle_bound
  let Q (p : ℝ×ℝ) :=
    D*‖ζ‖^e*(majorWeight d e (1-q) p.1*majorWeight d e (1-q) p.2)
  let G (k : ℕ) (p : ℝ×ℝ) := Q p*(1/2:ℝ)^e*(1/4:ℝ)^k
  let F (k : ℕ) (p : ℝ×ℝ) := W p*(ξ p)^(2*(k+e))*C p k
  have Wi : Continuous W :=
    ((nodeWeight_continuous d).comp continuous_fst).mul ((nodeWeight_continuous d).comp continuous_snd)
  have Zi : Continuous ξ := by
    unfold ξ exteriorArgument
    fun_prop
  have Cf (k : ℕ) : AEStronglyMeasurable (fun p => C p k) μ :=
    taylorCoeffZero_measurable (F := fun z p => K p z)
      (ae_of_all _ fun p => doubleKernel_entire A B p.1 p.2)
      (fun z => (doubleKernel_measurable A B z).aestronglyMeasurable) _
  have bound (k : ℕ) : ∀ᵐ p ∂μ, ‖F k p‖ ≤ G k p := by
    filter_upwards [ae_positive_pair] with p hp
    let x := Real.sqrt p.1
    let y := Real.sqrt p.2
    let R := s*x*y
    have xp : 0 < x := Real.sqrt_pos.2 hp.1
    have yp : 0 < y := Real.sqrt_pos.2 hp.2
    have Rp : 0 < R := by dsimp [R]; positivity
    have x2 : x^2 = p.1 := Real.sq_sqrt hp.1.le
    have y2 : y^2 = p.2 := Real.sq_sqrt hp.2.le
    have R2 : R = 2*‖ξ p‖ := by rw [argument_norm]; dsimp [x,y,R,s]; ring
    have zp' : 0 < ‖ξ p‖ := by linarith
    have circ {z : ℂ} (hz : z ∈ sphere 0 R) :
        ‖K p z‖ ≤ D*Real.exp (q*(p.1+p.2)) := by
      have h : ‖z‖ = s*x*y := by simpa only [mem_sphere,dist_zero_right,R] using hz
      simpa only [x2,y2] using Dg Ap Bp sp xp yp h
    have bn := norm_taylorCoeffZero_le (doubleKernel_entire A B p.1 p.2) Rp
      (fun _ => circ) (2*k+e)
    have cn : ‖ξ p‖/R = 1/2 := by rw [R2]; field_simp
    have S : 2*(k+e) = e+(2*k+e) := by omega
    change ‖W p*(ξ p)^(2*(k+e))*C p k‖ ≤ G k p
    rw [norm_mul,norm_mul,norm_pow,S,pow_add]
    calc
      _ ≤ (‖W p‖*‖ξ p‖^e*‖ξ p‖^(2*k+e))*(D*Real.exp (q*(p.1+p.2))/R^(2*k+e)) := by
        convert mul_le_mul_of_nonneg_left bn (show 0 ≤ ‖W p‖*‖ξ p‖^e*‖ξ p‖^(2*k+e) by positivity) using 1
        ring
      _ = G k p := by
        rw [show (‖W p‖*‖ξ p‖^e*‖ξ p‖^(2*k+e))*(D*Real.exp (q*(p.1+p.2))/R^(2*k+e)) =
          (‖W p‖*‖ξ p‖^e)*(D*Real.exp (q*(p.1+p.2)))*(‖ξ p‖/R)^(2*k+e) by rw [div_pow]; ring,
          cn,pow_add,pow_mul,show (1/2:ℝ)^2 = 1/4 by norm_num]
        unfold G Q majorWeight W
        rw [norm_mul,norm_nodeWeight hp.1,norm_nodeWeight hp.2,argument_norm,mul_pow,mul_pow]
        rw [mul_add q,Real.exp_add (q*p.1) (q*p.2)]
        rw [show -(1-q)*p.1 = -p.1+q*p.1 by ring,show -(1-q)*p.2 = -p.2+q*p.2 by ring,
          Real.exp_add,Real.exp_add]
        ring
  have Hq : Integrable Q μ :=
    ((integrable_majorWeight d e (sub_pos.mpr hq)).mul_prod
      (integrable_majorWeight d e (sub_pos.mpr hq))).const_mul _
  have geom (p : ℝ×ℝ) : HasSum (fun k => G k p) (Q p*(1/2:ℝ)^e*(1-(1/4:ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left _
  have intG : Integrable (fun p => ∑' k, G k p) μ :=
    ((Hq.mul_const _).mul_const _).congr (ae_of_all _ fun p => (geom p).tsum_eq.symm)
  have has (p : ℝ×ℝ) :
      HasSum (fun k => F k p) (W p*(ξ p)^e*((K p (ξ p)+(-1:ℂ)^e*K p (-ξ p))/2)) := by
    apply ((taylorCoeffZero_parity_hasSum (doubleKernel_entire A B p.1 p.2) (ξ p) he).mul_left
      (W p*(ξ p)^e)).congr_fun
    intro k
    dsimp [F,K,C]
    rw [show 2*(k+e) = e+(2*k+e) by omega,pow_add]
    ring
  exact hasSum_integral_of_dominated_convergence (f := fun p =>
      W p*(ξ p)^e*((K p (ξ p)+(-1:ℂ)^e*K p (-ξ p))/2)) G
    (fun k => ((Wi.mul (Zi.pow _)).aestronglyMeasurable).mul (Cf k)) bound
    (ae_of_all _ fun p => (geom p).summable) intG (ae_of_all _ has)

private theorem move_argument_power (d l : ℕ) (ζ : ℂ) {p : ℝ×ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    (nodeWeight d p.1*nodeWeight d p.2)*(exteriorArgument ζ p)^(2*l) =
      ζ^(2*l)*(nodeWeight (d+l) p.1*nodeWeight (d+l) p.2) := by
  have sqrtSq (t : ℝ) (ht : 0 ≤ t) : ((Real.sqrt t:ℝ):ℂ)^2 = (t:ℂ) := by
    rw [← ofReal_pow,Real.sq_sqrt ht]
  have Z : (((Real.sqrt p.1*Real.sqrt p.2:ℝ):ℂ))^2 = (p.1:ℂ)*p.2 := by
    rw [ofReal_mul,mul_pow,sqrtSq _ hp.1.le,sqrtSq _ hp.2.le]
  rw [exteriorArgument,mul_pow,pow_mul ((Real.sqrt p.1*Real.sqrt p.2:ℝ):ℂ) 2 l,Z,mul_pow]
  simp only [nodeWeight,pow_add]
  ring

theorem exterior_integral_hasSum {a : ℝ} (ha : 1 < a) (d : ℕ) {e : ℕ} (he : e ≤ 1)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hq : kernelRate (a-1) (1-a⁻¹) (2*‖ζ‖) < 1) :
    HasSum (fun k => ζ^(2*(k+e))*(((d+k+e).factorial:ℂ)^2)*
      ((normalizedNode (a/(a-1)^2) (d+k+e)).coeff (2*k+e):ℂ))
      (exteriorIntegral a d e ζ) := by
  apply (exchange_exterior ha d he hζ hq).congr_fun
  intro k
  rw [mul_assoc,normalizedNode_coefficient_double_moment ha,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_positive_pair] with p hp
  rw [move_argument_power d (k+e) ζ hp,Nat.add_assoc d k e]
  ring

/-- With (y=1/x) and (zeta^2=-cy), the Gamma integral equals the
spectral pencil times the exact factors displayed on the left. -/
theorem pencil_eq_exterior_integral {a : ℝ} (ha : 1 < a) (d : ℕ) {e : ℕ} (he : e ≤ 1)
    (hN : 0 < 2*d+e) {y : ℝ} (hy : y ≠ 0) (hy' : |y| < 1) {ζ : ℂ}
    (hζ : ζ^2 = ((-(a/(a-1)^2)*y:ℝ):ℂ))
    (hq : kernelRate (a-1) (1-a⁻¹) (2*‖ζ‖) < 1) :
    (((pencil (2*d+e) (a/(a-1)^2)).eval y⁻¹ /
      (y^2*(y⁻¹-1)^(2*(2*d+e)+1)):ℝ):ℂ) = ζ^(2*d)*exteriorIntegral a d e ζ := by
  let c := a/(a-1)^2
  have cp : 0 < c := div_pos (by linarith) (pow_pos (sub_pos.mpr ha) _)
  have zp : ζ ≠ 0 := by
    intro h
    have q := mul_ne_zero (neg_ne_zero.mpr cp.ne') hy
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hζ
    exact q (ofReal_eq_zero.mp hζ.symm)
  have S := Complex.hasSum_ofReal.mpr (pencil_hasSum_reflected hN c hy hy')
  let T (m : ℕ) := (((reflectedNode c m).coeff (2*d+e)*y^m:ℝ):ℂ)
  have z (m : ℕ) (hm : m ∈ Finset.range (d+e)) : T m = 0 := by
    have ml := Finset.mem_range.mp hm
    have diff : 2*m < 2*d+e := by omega
    simp only [T,Polynomial.coeff_eq_zero_of_natDegree_lt ((reflectedNode_natDegree_le c m).trans_lt diff),
      zero_mul,ofReal_zero]
  have shift := (hasSum_nat_add_iff' (d+e)).mpr (show HasSum T _ from S)
  rw [Finset.sum_eq_zero z,sub_zero] at shift
  have I := (exterior_integral_hasSum ha d he zp hq).mul_left (ζ^(2*d))
  apply shift.unique
  apply I.congr_fun
  intro k
  have N : 2*d+e ≤ 2*(k+(d+e)) := by omega
  have E : 2*(k+(d+e))-(2*d+e) = 2*k+e := by omega
  simp only [T,reflectedNode_coefficient cp.ne' N,E,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_natCast]
  have P : ζ^(2*d)*ζ^(2*(k+e)) = ((-(c:ℂ))*(y:ℂ))^(d+k+e) := by
    rw [← pow_add,show 2*d+2*(k+e) = 2*(d+k+e) by omega,pow_mul,hζ,ofReal_mul,ofReal_neg]
  rw [show k+(d+e) = d+k+e by omega,← mul_assoc,← mul_assoc,P,mul_pow]
  dsimp only [c]
  ring

end GLZ.ExteriorGamma
