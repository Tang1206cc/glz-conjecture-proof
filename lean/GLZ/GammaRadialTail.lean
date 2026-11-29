module

public import GLZ.GammaLaplace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Gamma

/-! Radial Gamma mass bounds below half the mean, including the inverse
second power required by the common Beta integral. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

noncomputable def gammaRadialWeight (m ρ t : ℝ) : ℝ :=
  t^(m-1)*Real.exp (-ρ*t)

noncomputable def gammaRadialMass (m ρ : ℝ) : ℝ := Real.Gamma m/ρ^m

theorem gammaRadialMass_pos {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    0 < gammaRadialMass m ρ :=
  div_pos (Real.Gamma_pos_of_pos hm) (Real.rpow_pos_of_pos hρ _)

theorem gammaRadialWeight_integrable {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    IntegrableOn (gammaRadialWeight m ρ) (Ioi 0) := GammaLaplace.gamma_majorant hm hρ

theorem integral_gammaRadialWeight {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    (∫ t in Ioi (0:ℝ), gammaRadialWeight m ρ t) = gammaRadialMass m ρ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := m-1) (b := ρ)
    one_pos (by linarith) hρ
  simpa only [gammaRadialWeight,gammaRadialMass,Real.rpow_one,sub_add_cancel,div_one,inv_one,
    mul_one,Real.rpow_neg hρ.le,div_eq_mul_inv,mul_comm (Real.Gamma m)] using h

private theorem half_exp_le : Real.exp (1/2) ≤ 7/4 := by
  apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
  rw [pow_two,← Real.exp_add,show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact Real.exp_one_lt_three.le.trans (by norm_num)

theorem gammaRadial_half_bound {m s ρ : ℝ} (hm : 0 < m) (hs : 0 < s) (hρ : 0 < ρ) :
    (∫ t in Ioc (0:ℝ) (m/(2*ρ)), gammaRadialWeight s ρ t) ≤
      gammaRadialMass s ρ*(2:ℝ)^(m-s)*(7/8:ℝ)^m := by
  let T := m/(2*ρ)
  let F := gammaRadialWeight s ρ
  let G (t : ℝ) := Real.exp (m/2)*gammaRadialWeight s (2*ρ) t
  have I : IntegrableOn F (Ioi 0) := gammaRadialWeight_integrable hs hρ
  have J : IntegrableOn G (Ioi 0) :=
    (gammaRadialWeight_integrable hs (by positivity : 0 < 2*ρ)).const_mul _
  have sub : Ioc 0 T ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have H : (∫ t in Ioc (0:ℝ) T, F t) ≤ Real.exp (m/2)*gammaRadialMass s (2*ρ) := by
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) T, G t := by
        apply setIntegral_mono_on (I.mono_set sub) (J.mono_set sub) measurableSet_Ioc
        intro t ht
        have e : ρ*t ≤ m/2 := by
          have q := (le_div_iff₀ (show (0:ℝ) < 2*ρ by positivity)).mp ht.2
          linarith only [q]
        unfold F G gammaRadialWeight
        rw [mul_left_comm,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [e]))
          (Real.rpow_nonneg ht.1.le _)
      _ ≤ ∫ t in Ioi (0:ℝ), G t := by
        apply setIntegral_mono_set J _ (Filter.Eventually.of_forall (fun _ ht => sub ht))
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
        unfold G gammaRadialWeight
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      _ = _ := by unfold G; rw [integral_const_mul,integral_gammaRadialWeight hs (by positivity)]
  have E : Real.exp (m/2)*gammaRadialMass s (2*ρ) =
      gammaRadialMass s ρ*(2:ℝ)^(m-s)*(Real.exp (1/2)/2)^m := by
    unfold gammaRadialMass
    rw [show m/2 = (1/2:ℝ)*m by ring,Real.exp_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hρ.le,
      Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.div_rpow (Real.exp_pos _).le (by norm_num)]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (m-s)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) s).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) m).ne',
      (Real.rpow_pos_of_pos hρ s).ne'] <;> ring
  rw [E] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith only [half_exp_le]) hm.le)
    (mul_nonneg (gammaRadialMass_pos hs hρ).le (by positivity)))

theorem gammaRadial_inverse_two_mass {m ρ : ℝ} (hm : 2 < m) (hρ : 0 < ρ) :
    gammaRadialMass (m-2) ρ = gammaRadialMass m ρ*(ρ^2/((m-1)*(m-2))) := by
  have a : 0 < m-1 := by linarith
  have b : 0 < m-2 := by linarith
  have E : Real.Gamma m = (m-1)*((m-2)*Real.Gamma (m-2)) := by
    have A := Real.Gamma_add_one a.ne'
    have B := Real.Gamma_add_one b.ne'
    rw [sub_add_cancel] at A
    rw [show m-2+1 = m-1 by ring] at B
    rwa [← B]
  have Q : ρ^m = ρ^(m-2:ℝ)*ρ^2 := by
    rw [← Real.rpow_two,← Real.rpow_add hρ]
    congr 1
    ring
  unfold gammaRadialMass
  rw [E,Q]
  field_simp [a.ne',b.ne',hρ.ne',(Real.rpow_pos_of_pos hρ (m-2)).ne'] <;> ring

theorem gammaRadial_inverse_two_kernel {m ρ : ℝ} {t : ℝ} (ht : 0 < t) :
    gammaRadialWeight m ρ t*t^(-2:ℝ) = gammaRadialWeight (m-2) ρ t := by
  unfold gammaRadialWeight
  rw [mul_right_comm,← Real.rpow_add ht]
  congr 2
  ring

theorem gammaRadial_half_weighted_bound {m ρ : ℝ} (hm : 2 < m) (hρ : 0 < ρ)
    (hρ₂ : ρ^2 ≤ (m-1)*(m-2)) :
    (∫ t in Ioc (0:ℝ) (m/(2*ρ)), gammaRadialWeight m ρ t*(1+t^(-2:ℝ))) ≤
      5*gammaRadialMass m ρ*(7/8:ℝ)^m := by
  let T := m/(2*ρ)
  let J := Ioc (0:ℝ) T
  have mp : 0 < m := by linarith
  have m₂ : 0 < m-2 := by linarith
  have i : IntegrableOn (gammaRadialWeight m ρ) J :=
    (gammaRadialWeight_integrable mp hρ).mono_set Ioc_subset_Ioi_self
  have j : IntegrableOn (gammaRadialWeight (m-2) ρ) J :=
    (gammaRadialWeight_integrable m₂ hρ).mono_set Ioc_subset_Ioi_self
  have eq : (∫ t in J, gammaRadialWeight m ρ t*(1+t^(-2:ℝ))) =
      (∫ t in J, gammaRadialWeight m ρ t)+(∫ t in J, gammaRadialWeight (m-2) ρ t) := by
    rw [← integral_add i j]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change gammaRadialWeight m ρ t*(1+t^(-2:ℝ)) =
      gammaRadialWeight m ρ t+gammaRadialWeight (m-2) ρ t
    rw [mul_add,mul_one,gammaRadial_inverse_two_kernel ht.1]
  have A := gammaRadial_half_bound mp mp hρ
  rw [sub_self,Real.rpow_zero,mul_one] at A
  have B := gammaRadial_half_bound mp m₂ hρ
  rw [show m-(m-2) = (2:ℝ) by ring,Real.rpow_two,gammaRadial_inverse_two_mass hm hρ] at B
  have c : ρ^2/((m-1)*(m-2)) ≤ 1 :=
    (div_le_one (mul_pos (by linarith) m₂)).mpr hρ₂
  have d : gammaRadialMass m ρ*(ρ^2/((m-1)*(m-2)))*2^2*(7/8:ℝ)^m ≤
      4*gammaRadialMass m ρ*(7/8:ℝ)^m := by
    have p := mul_le_mul_of_nonneg_left c (gammaRadialMass_pos mp hρ).le
    have q := mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (2:ℝ)^2*(7/8:ℝ)^m)
    linarith only [q]
  rw [eq]
  exact (add_le_add A (B.trans d)).trans_eq (by ring)

theorem half_gamma_shape_numbers {N : ℕ} (hN : 400 ≤ N) :
    let m := (N:ℝ)+1/2
    (7/8:ℝ)^m ≤ 1/100 ∧ 50000*m^3*(7/8:ℝ)^m ≤ 1/100 := by
  let m := (N:ℝ)+1/2
  let u (n : ℕ) := ((n:ℝ)+1)^3*(7/8:ℝ)^n
  have N₀ : (400:ℝ) ≤ N := by exact_mod_cast hN
  have ep : (N:ℝ) ≤ m := by unfold m; linarith
  have P : (7/8:ℝ)^m ≤ (7/8:ℝ)^N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ep
  have base : (7/8:ℝ)^(400:ℕ) ≤ (1/2:ℝ)^(50:ℕ) := by
    rw [show (400:ℕ) = 8*50 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 50
  have e₀ : (1/2:ℝ)^(50:ℕ) ≤ 1/100 := by norm_num
  have E : (7/8:ℝ)^m ≤ 1/100 :=
    P.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hN).trans (base.trans e₀))
  have X : m^3 ≤ ((N:ℝ)+1)^3 := by
    apply pow_le_pow_left₀ (by unfold m; positivity)
    unfold m
    linarith
  have mono : AntitoneOn u (Ici 400) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    have h : (400:ℝ) ≤ n := by exact_mod_cast hn
    have p : (n:ℝ)+2 ≤ (402/401)*((n:ℝ)+1) := by linarith only [h]
    calc
      _ = ((n:ℝ)+2)^3*((7/8:ℝ)^n*(7/8)) := by unfold u; rw [Nat.cast_add,Nat.cast_one,pow_succ]; ring
      _ ≤ ((402/401)*((n:ℝ)+1))^3*((7/8:ℝ)^n*(7/8)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p 3) (by positivity)
      _ = ((402/401:ℝ)^3*(7/8))*u n := by unfold u; rw [mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by unfold u; positivity) (by norm_num)
  have L := mono (show 400 ∈ Ici (400:ℕ) from mem_Ici.mpr le_rfl) (mem_Ici.mpr hN) hN
  refine ⟨E,?_⟩
  calc
    _ = 50000*(m^3*(7/8:ℝ)^m) := by ring
    _ ≤ 50000*u N := mul_le_mul_of_nonneg_left
      (mul_le_mul X P (Real.rpow_nonneg (by norm_num) _) (by positivity)) (by norm_num)
    _ ≤ 50000*u 400 := mul_le_mul_of_nonneg_left L (by norm_num)
    _ ≤ _ := by
      change 50000*((((400:ℕ):ℝ)+1)^3*(7/8:ℝ)^(400:ℕ)) ≤ 1/100
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left base (by positivity))
        (by positivity)).trans (by norm_num)

end GLZ.GammaExpectation
