module

public import GLZ.GammaRadialTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Three elementary radial bounds suffice for the saddle projection.
The bounds use a Gamma integral on the initial interval and a power
integral on the tail. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set MeasureTheory GLZ.GammaExpectation

theorem positiveSaddleCosine : (3/8:ℝ) ≤ Real.cos (3*Real.pi/8) := by
  have u : Real.sqrt 2 ≤ (17/12:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have cp : 0 < Real.cos (3*Real.pi/8) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩
  have q := Real.cos_two_mul (3*Real.pi/8)
  rw [show 2*(3*Real.pi/8) = Real.pi-Real.pi/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four] at q
  by_contra! h
  have n := pow_lt_pow_left₀ h cp.le (by decide : (2:ℕ) ≠ 0)
  nlinarith only [n,u,q]

private theorem log_one_add_lower {t : ℝ} (ht : 0 ≤ t) :
    t/(1+t) ≤ Real.log (1+t) := by
  have p : 0 < 1+t := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at h
  have e : t/(1+t) = 1-(1+t)⁻¹ := by
    field_simp [p.ne'] <;> ring
  rw [e]
  linarith only [h]

theorem saddlePower_exp_lower {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    Real.exp (-m*t) ≤ (1+t)^(-m) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1+t),Real.exp_le_exp]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+t by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (show Real.log (1+t) ≤ t by linarith only [h]) hm]

theorem saddlePower_exp_upper {m t T : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hT : t ≤ T) :
    (1+t)^(-m) ≤ Real.exp (-(m/(1+T))*t) := by
  have Tp : 0 < 1+T := by linarith only [ht,hT]
  have p : 0 < 1+t := by positivity
  have q : t/(1+T) ≤ t/(1+t) := div_le_div_of_nonneg_left ht p (by linarith only [hT])
  rw [Real.rpow_def_of_pos p,Real.exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (q.trans (log_one_add_lower ht)) hm
  rw [show m*(t/(1+T)) = (m/(1+T))*t by ring] at z
  linarith only [z]

private theorem exp_five_gt : (140:ℝ) < Real.exp 5 := by
  have e : (27/10:ℝ) < Real.exp 1 := (by norm_num : (27/10:ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h := pow_lt_pow_left₀ e (by norm_num) (by decide : (5:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul] at h
  rw [Nat.cast_ofNat,mul_one] at h
  exact (by norm_num : (140:ℝ) < (27/10)^5).trans h

theorem saddleCutoff_exp {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) :
    (1+Λ/(4*m))^(-(m-4)) ≤ 1/225 := by
  let t := Λ/(4*m)
  have mp : 0 < m := by linarith only [hm]
  have lp : 0 < Λ := by linarith only [hΛ]
  have tp : 0 < t := div_pos lp (by positivity)
  have D : 11/2 ≤ (m-4)*(t/(1+t)) := by
    have e : (m-4)*(t/(1+t)) = (m-4)*Λ/(4*m+Λ) := by
      unfold t
      field_simp [mp.ne'] <;> ring
    rw [e]
    apply (le_div_iff₀ (by positivity : 0 < 4*m+Λ)).mpr
    have p := mul_le_mul_of_nonneg_left hΛ (by linarith only [hm] : 0 ≤ m-19/2)
    nlinarith only [p,hm]
  have L := D.trans (mul_le_mul_of_nonneg_left (log_one_add_lower tp.le) (by linarith only [hm]))
  have E : (225:ℝ) < Real.exp (11/2) := by
    rw [show (11/2:ℝ) = 5+1/2 by norm_num,Real.exp_add]
    have a : (143:ℝ) < Real.exp 5 := by
      have g : (27/10:ℝ) < Real.exp 1 := (by norm_num : (27/10:ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
      have h := pow_lt_pow_left₀ g (by norm_num) (by decide : (5:ℕ) ≠ 0)
      rw [← Real.exp_nat_mul] at h
      rw [Nat.cast_ofNat,mul_one] at h
      exact (by norm_num : (143:ℝ) < (27/10)^5).trans h
    have b : (13/8:ℝ) ≤ Real.exp (1/2) := by
      simpa only [show (1+1/2+(1/2)^2/2:ℝ) = 13/8 by norm_num] using
        Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    exact (by norm_num : (225:ℝ) < 143*(13/8)).trans_le
      (mul_le_mul a.le b (by norm_num) (Real.exp_pos _).le)
  change (1+t)^(-(m-4)) ≤ _
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1+t)]
  apply (Real.exp_le_exp.mpr (show Real.log (1+t)*(-(m-4)) ≤ -(11/2:ℝ) by
    nlinarith only [L])).trans
  rw [Real.exp_neg,one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr E.le

theorem saddleHalfMass {ρ : ℝ} (hρ : 0 < ρ) :
    gammaRadialMass (1/2) ρ = Real.sqrt Real.pi/Real.sqrt ρ := by
  unfold gammaRadialMass
  rw [← Real.sqrt_eq_rpow,Real.Gamma_one_half_eq]

theorem saddleThreeHalvesMass {ρ : ℝ} (hρ : 0 < ρ) :
    gammaRadialMass (3/2) ρ = Real.sqrt Real.pi/(2*ρ*Real.sqrt ρ) := by
  unfold gammaRadialMass
  rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Real.Gamma_one_half_eq,Real.rpow_add hρ,Real.rpow_one,← Real.sqrt_eq_rpow]
  field_simp <;> ring

theorem saddleLocal_error_mass {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) :
    (8*m/Λ)*gammaRadialMass (3/2) ((8/11)*(m-3)) ≤ (3/10)*gammaRadialMass (1/2) m := by
  let q := (8/11:ℝ)*(m-3)
  have mp : 0 < m := by linarith only [hm]
  have lp : 0 < Λ := by linarith only [hΛ]
  have qp : 0 < q := by unfold q; linarith only [hm]
  have sqp := Real.sqrt_pos.mpr qp
  have smp := Real.sqrt_pos.mpr mp
  have pp := Real.sqrt_pos.mpr Real.pi_pos
  have a : m/q ≤ 7/5 := by
    apply (div_le_iff₀ qp).mpr
    unfold q
    linarith only [hm]
  have b : Real.sqrt m/Real.sqrt q ≤ 6/5 := by
    rw [← Real.sqrt_div mp.le]
    exact (Real.sqrt_le_left (by norm_num)).mpr (a.trans (by norm_num))
  have u : (4/Λ)*(m/q)*(Real.sqrt m/Real.sqrt q) ≤ 3/10 := by
    have l : (4:ℝ)/Λ ≤ 4/23 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΛ
    exact (mul_le_mul (mul_le_mul l a (by positivity) (by norm_num)) b (by positivity)
      (by norm_num)).trans (by norm_num)
  rw [saddleThreeHalvesMass qp,saddleHalfMass mp]
  calc
    _ = (Real.sqrt Real.pi/Real.sqrt m)*((4/Λ)*(m/q)*(Real.sqrt m/Real.sqrt q)) := by
      field_simp [lp.ne',qp.ne',sqp.ne',smp.ne'] <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left u (by positivity)).trans_eq (mul_comm _ _)

theorem saddleLeading_mass_lower {m Λ : ℝ} (hm : 401 ≤ m) (hΛ : 23 ≤ Λ) :
    (96/100)*gammaRadialMass (1/2) m ≤
      ∫ t in Ioc (0:ℝ) (Λ/(4*m)), gammaRadialWeight (1/2) (m+3) t := by
  let T := Λ/(4*m)
  let q := m+3
  let M := gammaRadialMass (1/2) m
  have mp : 0 < m := by linarith only [hm]
  have qp : 0 < q := by unfold q; positivity
  have Tp : 0 < T := div_pos (by linarith only [hΛ]) (by positivity)
  have w := gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2) qp
  have R : (99/100)*M ≤ gammaRadialMass (1/2) q := by
    have z : Real.sqrt q ≤ (100/99)*Real.sqrt m := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt qp.le,mul_pow,Real.sq_sqrt mp.le]
      unfold q
      linarith only [hm]
    change (99/100)*gammaRadialMass (1/2) m ≤ gammaRadialMass (1/2) q
    rw [saddleHalfMass mp,saddleHalfMass qp,← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr mp) (Real.sqrt_pos.mpr qp)).mpr
    have e := mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg Real.pi)
    nlinarith only [e]
  have G : gammaRadialMass (1/2) (q/8) ≤ 3*M := by
    change gammaRadialMass (1/2) (q/8) ≤ 3*gammaRadialMass (1/2) m
    rw [saddleHalfMass mp,saddleHalfMass (by positivity : 0 < q/8),← mul_div_assoc]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < q/8)) (Real.sqrt_pos.mpr mp)).mpr
    have e : Real.sqrt m ≤ 3*Real.sqrt (q/8) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt mp.le,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ q/8)]
      unfold q
      linarith only [hm]
    exact (mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg _)).trans_eq (by ring)
  have small : (∫ t in Ioi T, gammaRadialWeight (1/2) q t) ≤ 3/140*M := by
    let B (t : ℝ) := Real.exp (-5)*gammaRadialWeight (1/2) (q/8) t
    have I : IntegrableOn B (Ioi (0:ℝ)) := (gammaRadialWeight_integrable (by norm_num : (0:ℝ) < 1/2)
      (by positivity : 0 < q/8)).const_mul (Real.exp (-5))
    have H (t : ℝ) (ht : t ∈ Ioi T) : gammaRadialWeight (1/2) q t ≤ B t := by
      have p : q*T ≥ 23/4 := by
        have l : m*T = Λ/4 := by unfold T; field_simp [mp.ne'] <;> ring
        unfold q
        nlinarith only [hΛ,l,Tp]
      have e := mul_le_mul_of_nonneg_left (le_of_lt (show T < t from ht)) qp.le
      have v : -q*t ≤ -5+(-(q/8))*t := by linarith only [p,e]
      unfold B gammaRadialWeight
      rw [mul_left_comm,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr v) (Real.rpow_nonneg (Tp.trans ht).le _)
    have B₀ : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] B := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have hp : 0 < t := ht
      unfold B gammaRadialWeight
      positivity
    calc
      _ ≤ ∫ t in Ioi T, B t :=
        setIntegral_mono_on (w.mono_set (Ioi_subset_Ioi Tp.le))
          (I.mono_set (Ioi_subset_Ioi Tp.le)) measurableSet_Ioi H
      _ ≤ ∫ t in Ioi (0:ℝ), B t :=
        setIntegral_mono_set I B₀
          (Filter.Eventually.of_forall (fun _ ht => Ioi_subset_Ioi Tp.le ht))
      _ = Real.exp (-5)*gammaRadialMass (1/2) (q/8) := by
        unfold B
        rw [integral_const_mul,integral_gammaRadialWeight (by norm_num) (by positivity)]
      _ ≤ (1/140)*(3*M) := by
        apply mul_le_mul _ G (gammaRadialMass_pos (by norm_num) (by positivity)).le (by norm_num)
        rw [Real.exp_neg,one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr exp_five_gt.le
      _ = _ := by ring
  have I₀ : IntegrableOn (gammaRadialWeight (1/2) q) (Ioc (0:ℝ) T) := w.mono_set Ioc_subset_Ioi_self
  have I₁ := w.mono_set (Ioi_subset_Ioi Tp.le)
  have M₀ : (∫ t in Ioc (0:ℝ) T, gammaRadialWeight (1/2) q t)+
      (∫ t in Ioi T, gammaRadialWeight (1/2) q t) = gammaRadialMass (1/2) q := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi I₀ I₁,Ioc_union_Ioi_eq_Ioi Tp.le,
      integral_gammaRadialWeight (by norm_num) qp]
  have p := gammaRadialMass_pos (m := 1/2) (by norm_num) mp
  linarith only [M₀,R,small,p]

end GLZ.PositivePhase
