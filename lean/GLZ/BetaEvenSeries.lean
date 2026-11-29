module

public import GLZ.BetaInverseJets
public import GLZ.ScalarSeriesDerivative
import Mathlib.Analysis.Complex.TaylorSeries

/-! Summing the derivatives on the two branches leaves only even
powers. A geometric bound controls the derivative of this series. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric
open scoped Topology

private theorem beta_remainder_derivative_hasSum {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ < 7/20) :
    HasSum (fun n : ℕ => (betaCauchySeries g).coeff (n+1)*((n+1:ℕ):ℂ)*p^n)
      (deriv (betaInverseRemainder g) p) := by
  let R := betaInverseRemainder g
  let S := ball (0:ℂ) (7/20)
  have DA : DifferentiableOn ℂ R S := by
    intro z hz
    have q : ‖z‖ < 7/20 := by simpa only [dist_zero_right] using mem_ball.mp hz
    have e := q.trans (by norm_num : (7:ℝ)/20 < 3504/10000)
    exact ((betaInverseExponential_differentiableAt hg e).sub differentiableAt_id).differentiableWithinAt
  have D := (DA.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have H := Complex.hasSum_taylorSeries_on_ball D (show p ∈ S by
    simpa only [S,mem_ball,dist_zero_right] using hp)
  apply H.congr_fun
  intro n
  have fn : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have nn : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [betaCauchy_coefficient_eq hg,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  simp only [sub_zero,smul_eq_mul]
  field_simp [fn,nn]
  ring

noncomputable def betaEvenCoefficient (g : ℝ) (n : ℕ) : ℂ :=
  (betaCauchySeries g).coeff (2*n+1)*((2*n+1:ℕ):ℂ)

noncomputable def betaEvenSeries (g : ℝ) (y : ℂ) : ℂ :=
  1+∑' n : ℕ, betaEvenCoefficient g n*y^n

set_option maxHeartbeats 600000 in
theorem betaInverse_derivative_pair {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {p : ℂ} (hp : ‖p‖ < 7/20) :
    deriv (betaInverseExponential g) p+deriv (betaInverseExponential g) (-p) =
      2*betaEvenSeries g (p^2) := by
  let V := betaInverseExponential g
  let R := betaInverseRemainder g
  let F (w : ℂ) (n : ℕ) := (betaCauchySeries g).coeff (n+1)*((n+1:ℕ):ℂ)*w^n
  let J (n : ℕ) := F p n+F (-p) n
  have vp {w : ℂ} (hw : ‖w‖ < 7/20) : deriv V w = 1+deriv R w := by
    have e := hw.trans (by norm_num : (7:ℝ)/20 < 3504/10000)
    have h := ((betaInverseExponential_differentiableAt hg e).hasDerivAt.sub (hasDerivAt_id w)).deriv
    change deriv R w = deriv V w-1 at h
    rw [h]
    ring
  have Sp : HasSum (F p) (deriv R p) := beta_remainder_derivative_hasSum hg hp
  have Sn : HasSum (F (-p)) (deriv R (-p)) :=
    beta_remainder_derivative_hasSum hg (by simpa only [norm_neg] using hp)
  have SJ : HasSum J (deriv R p+deriv R (-p)) := Sp.add Sn
  have e (n : ℕ) : J (2*n) = 2*(betaEvenCoefficient g n*(p^2)^n) := by
    have P : (-p)^(2*n) = (p^2)^n := by rw [pow_mul,neg_sq]
    unfold J F betaEvenCoefficient
    rw [P,pow_mul p]
    ring
  have o (n : ℕ) : J (2*n+1) = 0 := by
    have P : (-p)^(2*n+1) = -(p^(2*n+1)) := by
      rw [pow_succ,pow_succ,pow_mul (-p),neg_sq,← pow_mul,mul_neg]
    unfold J F
    rw [P]
    ring
  have SE : Summable (fun n : ℕ => J (2*n)) :=
    SJ.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by intro i j h; change 2*i = 2*j at h; omega)
  have SO : Summable (fun n : ℕ => J (2*n+1)) :=
    SJ.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by intro i j h; change 2*i+1 = 2*j+1 at h; omega)
  have T : HasSum J ((∑' n : ℕ, J (2*n))+(∑' n : ℕ, J (2*n+1))) :=
    SE.hasSum.even_add_odd SO.hasSum
  have E := SJ.unique T
  simp only [e,o,tsum_zero,add_zero,tsum_mul_left] at E
  rw [vp hp,vp (by simpa only [norm_neg] using hp)]
  change (1+deriv R p)+(1+deriv R (-p)) = _
  rw [show (1+deriv R p)+(1+deriv R (-p)) = 2+(deriv R p+deriv R (-p)) by ring,E]
  unfold betaEvenSeries
  ring

private theorem bound_even_coefficient_geom {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) (n : ℕ) :
    ‖betaEvenCoefficient g n‖ ≤ ((205/1000)*(20/7))*(3*(20/7)^2)^n := by
  have threeBound (n : ℕ) : 2*n+1 ≤ 3^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  have L : (2:ℝ)*(n:ℝ)+1 ≤ 3^n := by exact_mod_cast threeBound n
  unfold betaEvenCoefficient
  rw [norm_mul,Complex.norm_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  calc
    _ ≤ ((205/1000)*(20/7)^(2*n+1))*(2*(n:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (betaCauchy_coefficient_bound hg _) (by positivity)
    _ ≤ ((205/1000)*(20/7)^(2*n+1))*3^n :=
      mul_le_mul_of_nonneg_left L (by positivity)
    _ = _ := by rw [pow_succ (20/7:ℝ),pow_mul (20/7:ℝ),mul_pow (3:ℝ)]; ring

private theorem betaEven_tail_geometric (n : ℕ) :
    (((n:ℝ)+2)*(2*((n:ℝ)+2)+1))*(1/30)^(n+1) ≤ (1/3)*(3/40)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have p : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h : ((n:ℝ)+3)*(2*((n:ℝ)+3)+1) ≤ (9/4)*(((n:ℝ)+2)*(2*((n:ℝ)+2)+1)) := by
      nlinarith only [p,sq_nonneg (n:ℝ)]
    have A := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/30) (n+1))
    calc
      _ = (((n:ℝ)+3)*(2*((n:ℝ)+3)+1))*(1/30)^(n+1)*(1/30) := by
        push_cast
        rw [pow_succ]
        ring
      _ ≤ (3/40)*(((n:ℝ)+2)*(2*((n:ℝ)+2)+1)*(1/30)^(n+1)) := by linarith only [A]
      _ ≤ (3/40)*((1/3)*(3/40)^n) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ (3/40:ℝ) n]; ring

theorem betaEvenSeries_derivative_bound {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    {y : ℂ} (hy : ‖y‖ ≤ 1/256) :
    DifferentiableAt ℂ (betaEvenSeries g) y ∧ ‖deriv (betaEvenSeries g) y‖ ≤ 2 := by
  let R : ℝ := 20/7
  let C : ℝ := 205/1000
  let D (n : ℕ) := betaEvenCoefficient g (n+1)*((n+1:ℕ):ℂ)*y^n
  have F : HasDerivAt (betaEvenSeries g) (∑' n, D n) y := by
    apply (hasDerivAt_scalar_tsum (C := C*R) (q := 3*R^2) (r := 1/100)
      (by unfold C R; norm_num) (by unfold R; norm_num) (by norm_num) (by unfold R; norm_num)
      (bound_even_coefficient_geom hg) (hy.trans_lt (by norm_num))).const_add
  have e₀ : ‖D 0‖ ≤ (71/100)^2/2 := by
    have E : D 0 = (betaCauchySeries g).coeff 3*(3:ℂ) := by norm_num [D,betaEvenCoefficient]
    rw [E,norm_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
    have a := mul_le_mul_of_nonneg_right (betaCauchy_coefficient_three_bound hg) (by norm_num : (0:ℝ) ≤ 3)
    have b := pow_le_pow_left₀ hg.1 hg.2 2
    linarith only [a,b]
  have tail (n : ℕ) : ‖D (n+1)‖ ≤ (C*R^3/3)*(3/40)^n := by
    have L : R^2*‖y‖ ≤ 1/30 := (mul_le_mul_of_nonneg_left hy (sq_nonneg R)).trans (by unfold R; norm_num)
    have W : 0 ≤ R^2*‖y‖ := mul_nonneg (sq_nonneg R) (norm_nonneg _)
    let k := n+2
    have a := betaCauchy_coefficient_bound hg (2*k+1)
    change ‖(betaCauchySeries g).coeff (2*k+1)‖ ≤ C*R^(2*k+1) at a
    change ‖((betaCauchySeries g).coeff (2*k+1))*((2*k+1:ℕ):ℂ)*(k:ℂ)*y^(n+1)‖ ≤ _
    rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    calc
      _ ≤ (C*R^(2*k+1))*(2*(k:ℝ)+1)*(k:ℝ)*‖y‖^(n+1) := by
        gcongr
      _ = (C*R^3)*((k:ℝ)*(2*(k:ℝ)+1))*(R^2*‖y‖)^(n+1) := by
        rw [show 2*k+1 = 3+2*(n+1) by omega,pow_add R,pow_mul R,mul_pow]
        ring
      _ ≤ (C*R^3)*((k:ℝ)*(2*(k:ℝ)+1))*(1/30)^(n+1) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ W L _) (by unfold C R; positivity)
      _ ≤ (C*R^3)*((1/3)*(3/40)^n) := by
        have T := mul_le_mul_of_nonneg_left (betaEven_tail_geometric n)
          (by unfold C R; positivity : 0 ≤ C*R^3)
        simpa only [k,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using T
      _ = _ := by ring
  have sg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/40) (by norm_num)).mul_left (C*R^3/3)
  have st : Summable (fun n => ‖D (n+1)‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) tail sg
  have sd : Summable (fun n => ‖D n‖) := (summable_nat_add_iff 1).mp st
  have T := st.tsum_le_tsum tail sg
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/40) (by norm_num)] at T
  have B := norm_tsum_le_tsum_norm sd
  rw [← sd.sum_add_tsum_nat_add 1] at B
  simp only [Finset.sum_range_one] at B
  refine ⟨F.differentiableAt,?_⟩
  rw [F.deriv]
  norm_num [C,R] at T e₀
  linarith only [B,T,e₀]

end GLZ.WaveNodes
