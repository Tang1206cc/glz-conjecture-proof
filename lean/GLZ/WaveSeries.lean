module

public import GLZ.WaveBounds
public import GLZ.SeriesEvaluation
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The signed two-velocity series equals the spectral pencil at small
negative arguments, with absolute convergence prior to regrouping. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset NodeBounds

noncomputable def term (N : ℕ) (b v r : ℝ) (j k : ℕ) : ℝ :=
  (-1:ℝ)^(j+1)*(v*((j:ℝ)+1))^N * beta b j*r^(j+1) * (gamma b j k*r^k)

private theorem weighted_node {b : ℝ} (hb : 0 < b) (v r : ℝ) (n j k : ℕ) :
    weight b j (j+1+k)*(v*((j:ℝ)+1))^n*(-r)^(j+1+k) = term n b v r j k := by
  rw [weight_at_offset hb,show -r=(-1:ℝ)*r by ring,mul_pow (-1:ℝ) r,pow_add (-1:ℝ) (j+1) k,pow_add r (j+1) k]
  unfold term
  have e : (-1:ℝ)^k*(-1)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((-1:ℝ)^(j+1)*(v*(j+1))^n*beta b j*r^(j+1)*gamma b j k*r^k)*e

theorem node_times_power {a : ℝ} (ha : 1 < a) (n l : ℕ) (r : ℝ) :
    value (a/(a-1)^2) n (l+1)*(-r)^(l+1) =
      ∑ ij ∈ antidiagonal l, (term n a (a/(a-1)) r ij.1 ij.2 +
        term n a⁻¹ (-(1/(a-1))) r ij.1 ij.2) := by
  rw [node_two_waves ha (Nat.zero_lt_succ _),add_mul,sum_mul,sum_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => term n a (a/(a-1)) r i j + term n a⁻¹ (-(1/(a-1))) r i j),sum_add_distrib]
  have eq (b : ℝ) (hb : 0 < b) (v : ℝ) :
      (∑ j ∈ range (l+1),weight b j (l+1)*(v*((j:ℝ)+1))^n*(-r)^(l+1)) =
      ∑ j ∈ range (l+1),term n b v r j (l-j) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show l+1=j+1+(l-j) by omega]
    exact weighted_node hb v r n j (l-j)
  exact congrArg₂ (·+·) (eq a (by linarith) _) (eq a⁻¹ (inv_pos.mpr (by linarith)) _)

private noncomputable def major (N : ℕ) (v r : ℝ) (j k : ℕ) : ℝ :=
  (|v|^N*((j:ℝ)+1)^N*Real.exp (j+1)*r^(j+1))*((((j:ℝ)+1)*r)^k/(k.factorial:ℝ))

private theorem term_bound {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (v : ℝ) (N j k : ℕ) :
    ‖term N b v r j k‖ ≤ major N v r j k := by
  rw [term,Real.norm_eq_abs]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hr,
    abs_of_pos (show (0:ℝ)<j+1 by positivity),abs_of_pos (beta_pos hb _),abs_of_pos (gamma_pos hb _ _),mul_pow]
  have B := beta_le_exp hb j
  have G := gamma_le_exp_term hb j k
  have bound := mul_le_mul B G (gamma_pos hb j k).le (Real.exp_pos _).le
  calc _ = (|v|^N*((j:ℝ)+1)^N*r^(j+1)*r^k)*(beta b j*gamma b j k) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)
       _ = _ := by unfold major; rw [mul_pow]; ring

private theorem exp_sum_real (x : ℝ) : (∑' k : ℕ, x^k/(k.factorial:ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

private theorem major_summable {r : ℝ} (hr : 0 ≤ r) (small : r*Real.exp (1+r) < 1) (N : ℕ) (v : ℝ) :
    Summable (fun ij : ℕ × ℕ => major N v r ij.1 ij.2) := by
  apply (summable_prod_of_nonneg (fun ij => show 0 ≤ major N v r ij.1 ij.2 by unfold major; positivity)).mpr
  constructor
  · intro j
    exact (Real.summable_pow_div_factorial (((j:ℝ)+1)*r)).mul_left (|v|^N*((j:ℝ)+1)^N*Real.exp (j+1)*r^(j+1))
  · let t := r*Real.exp (1+r)
    have tn : ‖t‖ < 1 := by simpa only [t,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr (Real.exp_pos _).le)] using small
    have geometricBound := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^N*t^n) 1).mpr (summable_pow_mul_geometric_of_norm_lt_one N tn)
    apply (geometricBound.mul_left (|v|^N)).congr
    intro j
    simp only [major,tsum_mul_left,exp_sum_real,Nat.cast_add_one]
    have e : Real.exp ((j:ℝ)+1)*Real.exp (((j:ℝ)+1)*r) = Real.exp (1+r)^(j+1) := by
      rw [← Real.exp_add,← Real.exp_nat_mul,Nat.cast_add_one]
      congr 1
      ring
    dsimp [t]
    rw [mul_pow,← e]
    ring

theorem term_summable {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    (small : r*Real.exp (1+r) < 1) (N : ℕ) (v : ℝ) :
    Summable (fun ij : ℕ × ℕ => term N b v r ij.1 ij.2) :=
  (major_summable hr small N v).of_norm_bounded (fun ij => term_bound hb hr v N ij.1 ij.2)

private theorem diagonal_hasSum (f : ℕ × ℕ → ℝ) (h : Summable f) :
    HasSum (fun n => ∑ p ∈ antidiagonal n, f p) (∑' p, f p) := by
  let E := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hf : Summable (fun x : Σ n : ℕ, antidiagonal n => f (x.2 : ℕ × ℕ)) := E.summable_iff.mpr h
  have summed := hf.sigma' (fun n => (hasSum_fintype _).summable)
  have value := hf.tsum_sigma' (fun n => (hasSum_fintype _).summable)
  rw [← E.tsum_eq f,show (fun a => f (E a)) = (fun a : Σ n : ℕ,antidiagonal n => f (a.2:ℕ × ℕ)) from rfl,value]
  simpa only [tsum_fintype,sum_coe_sort] using summed.hasSum

/-- Once both residue sums converge absolutely, the coefficient identity
identifies their sum with the actual spectral pencil. -/
theorem pencil_two_waves_of_summable {a r : ℝ} (ha : 1 < a) {N : ℕ} (hn : 0 < N)
    (fast : Summable (fun ij : ℕ×ℕ => term N a (a/(a-1)) r ij.1 ij.2))
    (slow : Summable (fun ij : ℕ×ℕ => term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2)) :
    (1+r)^(2*N+1)*(∑' ij : ℕ × ℕ, (term N a (a/(a-1)) r ij.1 ij.2 +
      term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2)) = -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  let f (ij : ℕ × ℕ) := term N a (a/(a-1)) r ij.1 ij.2 + term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2
  have hf : Summable f := fast.add slow
  have H : HasSum (fun m : ℕ => value (a/(a-1)^2) N m*(-r)^m) (∑' ij, f ij) := by
    rw [← hasSum_nat_add_iff' 1]
    have zero : value (a/(a-1)^2) N 0 = 0 := by obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact value_at_zero _ _
    simp only [sum_range_one,zero,zero_mul,sub_zero]
    simpa only [node_times_power ha] using diagonal_hasSum f hf
  simpa only [sub_neg_eq_add] using pencil_evaluation_from_nodes hn H

/-- The absolutely convergent double sum for the near-origin range. -/
theorem pencil_two_waves {a r : ℝ} (ha : 1 < a) (hr : 0 ≤ r)
    (small : r*Real.exp (1+r) < 1) {N : ℕ} (hn : 0 < N) :
    (1+r)^(2*N+1)*(∑' ij : ℕ × ℕ, (term N a (a/(a-1)) r ij.1 ij.2 +
      term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2)) = -r*(pencil N (a/(a-1)^2)).eval (-r) := by
  have ap : 0 < a := by linarith
  exact pencil_two_waves_of_summable ha hn (term_summable ap hr small N _)
    (term_summable (inv_pos.mpr ap) hr small N _)

end GLZ.WaveNodes
