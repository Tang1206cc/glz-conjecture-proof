module

public import GLZ.BesselSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! On a bounded order disk the hypergeometric tail is uniformly
geometric. The series is therefore entire in the order parameter. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Metric
open scoped BigOperators

private noncomputable def besselSeriesTerm (z : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  z^n*Complex.regularizedHGFunCoeff 0 {w} n

private theorem besselSeriesTerm_differentiable (z : ℂ) (n : ℕ) :
    Differentiable ℂ (besselSeriesTerm z n) := by
  have h : Differentiable ℂ (fun w : ℂ => (Complex.Gamma (w+(n:ℂ)))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)
  have E : besselSeriesTerm z n =
      fun w : ℂ => (z^n*(n.factorial:ℂ)⁻¹)*(Complex.Gamma (w+(n:ℂ)))⁻¹ := by
    funext w
    simp only [besselSeriesTerm,Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
      Multiset.map_singleton,Multiset.prod_singleton,one_div,mul_inv_rev]
    ring
  rw [E]
  exact h.const_mul _

private theorem besselSeriesTerm_geometric {z w : ℂ} {n : ℕ} (h : 2*‖z‖+1 ≤ ‖w+(n:ℂ)‖) :
    ‖besselSeriesTerm z (n+1) w‖ ≤ (1/2)*‖besselSeriesTerm z n w‖ := by
  have p : 0 < ‖w+(n:ℂ)‖ := lt_of_lt_of_le (by positivity) h
  have b : ∀ v ∈ ({w} : Multiset ℂ), v ≠ -(n:ℂ) := by
    intro v hv e
    have hw : v = w := Multiset.mem_singleton.mp hv
    rw [hw] at e
    simp only [e,neg_add_cancel,norm_zero,lt_irrefl] at p
  have e : besselSeriesTerm z (n+1) w =
      besselSeriesTerm z n w*(z/((w+(n:ℂ))*((n:ℂ)+1))) := by
    unfold besselSeriesTerm
    rw [pow_succ,Complex.regularizedHGFunCoeff_add_one (a := 0) (n := n) b]
    simp only [Multiset.map_zero,Multiset.prod_zero,Multiset.map_singleton,Multiset.prod_singleton]
    ring
  have c : 1 ≤ ‖(n:ℂ)+1‖ := by
    rw [show (n:ℂ)+1 = ((n+1:ℕ):ℂ) by push_cast; rfl,norm_natCast]
    exact_mod_cast (show 1 ≤ n+1 by omega)
  have r : ‖z/((w+(n:ℂ))*((n:ℂ)+1))‖ ≤ 1/2 := by
    rw [norm_div,norm_mul]
    apply (div_le_iff₀ (mul_pos p (zero_lt_one.trans_le c))).mpr
    have d := le_mul_of_one_le_right p.le c
    linarith only [h,d]
  rw [e,norm_mul,mul_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left r (norm_nonneg _)

theorem besselSeries_differentiable_order (z : ℂ) :
    Differentiable ℂ (fun b : ℂ => Complex.regularizedHGFun 0 {b} z) := by
  intro b
  let S := closedBall b 1
  let U := ball b 1
  let F := besselSeriesTerm z
  obtain ⟨K,K₀⟩ := exists_nat_gt (‖b‖+1+(2*‖z‖+1))
  have step (n : ℕ) (hn : K ≤ n) (w : ℂ) (hw : w ∈ S) :
      ‖F (n+1) w‖ ≤ (1/2)*‖F n w‖ := by
    have D : ‖w-b‖ ≤ 1 := by simpa only [S,mem_closedBall,dist_eq_norm] using hw
    have W : ‖w‖ ≤ ‖b‖+1 := by
      have h := norm_add_le (w-b) b
      rw [sub_add_cancel] at h
      linarith only [h,D]
    have N : (K:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have E := norm_sub_norm_le (n:ℂ) (-w)
    rw [norm_natCast,norm_neg,sub_neg_eq_add,add_comm (n:ℂ)] at E
    exact besselSeriesTerm_geometric (by linarith only [E,W,K₀,N])
  have bounded (n : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ w ∈ S, ‖F n w‖ ≤ c := by
    have O : IsCompact S := isCompact_closedBall _ _
    have C := (besselSeriesTerm_differentiable z n).continuous.norm
    obtain ⟨r,hr⟩ := bddAbove_def.mp (O.bddAbove_image C.continuousOn)
    exact ⟨max 0 r,le_max_left _ _,fun w hw => (hr _ ⟨w,hw,rfl⟩).trans (le_max_right _ _)⟩
  choose P P₀ P₁ using bounded
  let M := ∑ n ∈ Finset.range (K+1), P n
  have initial (n : ℕ) (hn : n ≤ K) (w : ℂ) (hw : w ∈ S) : ‖F n w‖ ≤ M :=
    (P₁ n w hw).trans (Finset.single_le_sum (fun j _ => P₀ j)
      (Finset.mem_range.mpr (by omega)))
  let D (n : ℕ) := M*(1/2:ℝ)^(n-K)
  have sumD : Summable D := by
    apply (summable_nat_add_iff K).mp
    have H := (summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).mul_left M
    simpa only [D,Nat.add_sub_cancel] using H
  have tail (j : ℕ) (w : ℂ) (hw : w ∈ S) : ‖F (j+K) w‖ ≤ M*(1/2:ℝ)^j := by
    induction j with
    | zero => simpa only [zero_add,pow_zero,mul_one] using initial K le_rfl w hw
    | succ j ih =>
      rw [show j+1+K = j+K+1 by omega,pow_succ]
      exact (step (j+K) (by omega) w hw).trans
        ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))
  have bound (n : ℕ) (w : ℂ) (hw : w ∈ U) : ‖F n w‖ ≤ D n := by
    have W : w ∈ S := ball_subset_closedBall hw
    by_cases h : K ≤ n
    · have e := tail (n-K) w W
      simpa only [Nat.sub_add_cancel h,D] using e
    · have nr : n ≤ K := by omega
      unfold D
      rw [Nat.sub_eq_zero_of_le nr,pow_zero,mul_one]
      exact initial n nr w W
  have A := Complex.differentiableOn_tsum_of_summable_norm sumD
    (fun n => (besselSeriesTerm_differentiable z n).differentiableOn (s := U)) isOpen_ball bound
  have e : (fun w => ∑' n, F n w) = fun w : ℂ => Complex.regularizedHGFun 0 {w} z :=
    funext fun w => (besselSeries_eq_tsum w z).symm
  rw [e] at A
  exact A.differentiableAt (Metric.ball_mem_nhds b zero_lt_one)

end GLZ.WaveNodes
