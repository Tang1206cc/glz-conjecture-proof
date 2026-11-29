module

public import GLZ.FirstProbeShape
public import GLZ.WavePair
public import GLZ.WaveStirling

/-! Bound the unsigned double-series mass by the dominant node and
two summable tails. The amplitude factor is common to the bound and
the central term, including when the velocities almost cancel. -/

@[expose] public section

namespace GLZ.FirstProbe

open Finset Real WaveNodes

noncomputable def nodeWeight (N : ℕ) (a r : ℝ) (i : ℕ) :=
  ((i:ℝ)+1)^N * r^(i+1) * beta a i

noncomputable def mass (N : ℕ) (a r : ℝ) (i k : ℕ) :=
  ((i:ℝ)+1)^N * r^(i+1+k) * amplitude N a i k

theorem mass_pos {N : ℕ} (hn : 0 < N) {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (i k : ℕ) :
    0 < mass N a r i k := by
  unfold mass
  positivity [amplitude_pos ha hn i k]

theorem central_mass {a r : ℝ} (ha : 1 < a) (hr : 0 < r) (N J : ℕ) :
    nodeWeight N a r J * centralFactor N a J ≤ mass N a r J 0 := by
  have h := mul_le_mul_of_nonneg_left (central_lower ha N J)
    (show 0 ≤ ((J:ℝ)+1)^N*r^(J+1) by positivity)
  simpa only [nodeWeight, mass, Nat.add_zero, mul_assoc, mul_comm (centralFactor N a J)] using h

private noncomputable def model (N m t : ℝ) (k : ℕ) :=
  (1+2*(m+k)/N)*(t^k/(k.factorial:ℝ))

private theorem model_hasSum (N m t : ℝ) :
    HasSum (model N m t) (exp t*(1+2*(m+t)/N)) := by
  let E (k : ℕ) := t^k/(k.factorial:ℝ)
  have he : HasSum E (exp t) := by
    rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial t).hasSum
  have hm : HasSum (fun k : ℕ => (k:ℝ)*E k) (t*exp t) := by
    apply (hasSum_nat_add_iff' (f := fun k : ℕ => (k:ℝ)*E k) 1).mp
    simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
    apply (he.mul_left t).congr_fun
    intro k
    simp only [E,Nat.cast_add_one,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    have hp : (k:ℝ)+1 ≠ 0 := by positivity
    have hk : (k.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  have h := (he.mul_left (1+2*m/N)).add (hm.mul_left (2/N))
  rw [show exp t*(1+2*(m+t)/N) = (1+2*m/N)*exp t+(2/N)*(t*exp t) by ring]
  apply h.congr_fun
  intro k
  simp only [model,E]
  ring

private theorem majorizes {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    {N : ℕ} (hn : 0 < N) (i J k : ℕ) :
    mass N a r i k ≤ nodeWeight N a r i * centralFactor N a J *
      model N (max ((J:ℝ)+1) ((i:ℝ)+1)) ((i+1)*r) k := by
  have cf := centralFactor_pos ha hn J
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have bp : 0 < beta a i := beta_pos (by linarith) _
  have g := gamma_le_exp_term (b := a) (by linarith) i k
  have h := amplitude_upper ha hn J i k
  push_cast at h
  let p := 1+2*(max ((J:ℝ)+1) ((i:ℝ)+1)+k)/(N:ℝ)
  have pp : 0 ≤ p := by
    have mx : 0 ≤ max ((J:ℝ)+1) ((i:ℝ)+1) := (by positivity : 0 ≤ (J:ℝ)+1).trans (le_max_left _ _)
    dsimp [p]; positivity
  calc
    _ ≤ (((i:ℝ)+1)^N * r^(i+1+k)) * (p*centralFactor N a J*(beta a i*gamma a i k)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (((i:ℝ)+1)^N * r^(i+1+k)) *
        (p*centralFactor N a J*(beta a i*(((i:ℝ)+1)^k/(k.factorial:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left g bp.le) (by positivity)) (by positivity)
    _ = _ := by simp only [nodeWeight, model, p, pow_add r (i+1), mul_pow]; ring

theorem row_le {a r : ℝ} (ha : 1 < a) (hr : 0 < r)
    {N : ℕ} (hn : 0 < N) (i J : ℕ) :
    (∑' k : ℕ, mass N a r i k) ≤
      nodeWeight N a r i * centralFactor N a J * envelope N (J+1) (i+1) r := by
  have h := model_hasSum (N:ℝ) (max ((J:ℝ)+1) ((i:ℝ)+1)) (((i:ℝ)+1)*r)
  have h' := h.mul_left (nodeWeight N a r i * centralFactor N a J)
  have s : Summable (mass N a r i) := h'.summable.of_nonneg_of_le
    (fun k => (mass_pos hn ha hr i k).le) (majorizes ha hr hn i J)
  exact (s.tsum_le_tsum (majorizes ha hr hn i J) h'.summable).trans_eq h'.tsum_eq

theorem nodeWeight_relative {a : ℝ} (ha : 1 ≤ a) (N i J : ℕ) :
    let r := NegativeClock.small N a (J+1)
    nodeWeight N a r i ≤
      (77/50)*nodeWeight N a r J *
        (sqrt (((J:ℝ)+1)/((i:ℝ)+1))*exp (-(N:ℝ)*phi (((i:ℝ)+1)/((J:ℝ)+1)))) := by
  let K := NegativeClock.normalizer a
  let j := (J:ℝ)+1
  let l := (i:ℝ)+1
  let r := NegativeClock.small N a (J+1)
  have kp : 0 < K := exp_pos _
  have jp : 0 < j := by dsimp [j]; positivity
  have lp : 0 < l := by dsimp [l]; positivity
  have eK : K*r = exp (-(N:ℝ)/j) := by
    dsimp only [r,NegativeClock.small]
    rw [Nat.cast_add_one,mul_div_cancel₀ _ kp.ne']
  have e (m : ℕ) : K^(m+1) * r^(m+1) * (((m:ℝ)+1)^N) =
      exp ((N:ℝ)*log ((m:ℝ)+1) - ((m:ℝ)+1)*((N:ℝ)/j)) := by
    have E : exp ((N:ℝ)*log ((m:ℝ)+1)) = ((m:ℝ)+1)^N := by
      rw [exp_nat_mul, exp_log (by positivity)]
    rw [← mul_pow K r, eK, ← E, ← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have ex : exp ((N:ℝ)*log l-l*((N:ℝ)/j)) =
      exp ((N:ℝ)*log j-j*((N:ℝ)/j))*exp (-(N:ℝ)*phi (l/j)) := by
    rw [← exp_add,phi,log_div lp.ne' jp.ne']
    congr 1
    field_simp
    ring
  have h : beta a i*sqrt l/K^(i+1) ≤ (77/50)*(beta a J*sqrt j/K^(J+1)) := by
    simpa only [show (154/100 : ℝ) = 77/50 by norm_num] using beta_normalized_ratio ha i J
  have eq (m : ℕ) : nodeWeight N a r m =
      (beta a m*sqrt ((m:ℝ)+1)/K^(m+1)) *
      exp ((N:ℝ)*log ((m:ℝ)+1)-((m:ℝ)+1)*((N:ℝ)/j)) / sqrt ((m:ℝ)+1) := by
    rw [← e m]
    unfold nodeWeight
    have sp : 0 < sqrt ((m:ℝ)+1) := by positivity
    field_simp
  change nodeWeight N a r i ≤ (77/50)*nodeWeight N a r J*_
  rw [eq i,eq J]
  change (beta a i*sqrt l/K^(i+1))*exp ((N:ℝ)*log l-l*((N:ℝ)/j)) / sqrt l ≤
    (77/50)*((beta a J*sqrt j/K^(J+1))*exp ((N:ℝ)*log j-j*((N:ℝ)/j)) / sqrt j)*
      (sqrt (j/l)*exp (-(N:ℝ)*phi (l/j)))
  rw [ex,sqrt_div jp.le]
  calc
    _ ≤ ((77/50)*(beta a J*sqrt j/K^(J+1)) *
        (exp ((N:ℝ)*log j-j*((N:ℝ)/j))*exp (-(N:ℝ)*phi (l/j)))) / sqrt l :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by field_simp

end GLZ.FirstProbe
