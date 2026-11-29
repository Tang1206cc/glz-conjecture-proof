module

public import GLZ.Oscillation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! At zero spectral parameter the Möbius recurrence becomes repeated weighted
differentiation. The strict oscillations persist in a parameter neighborhood
whose size may depend on the order. -/

@[expose] public section

namespace GLZ

open Polynomial Set Filter
open scoped Topology

def Oscillates (p : ℝ[X]) (n : ℕ) : Prop :=
  ∃ x : ℕ → ℝ, (∀ j < n, x j ∈ Ioo (0:ℝ) 1) ∧
    (∀ j, j+1 < n → x j < x (j+1)) ∧
    ∀ j < n, 0 < (-1:ℝ)^(n+j)*p.eval (x j)

theorem oscillates_step {n : ℕ} (hn : 0 < n) {p : ℝ[X]} (hp : Oscillates p n)
    (p0 : p.eval 0 = 0) (p1 : p.eval 1 = 0) :
    Oscillates (X * mobiusEuler p) (n+1) := by
  obtain ⟨x,inside,inc,signs⟩ := hp
  let edge (j : ℕ) : ℝ := if j=0 then 0 else if j≤n then x (j-1) else 1
  have zero : edge 0 = 0 := by simp [edge]
  have last : edge (n+1) = 1 := by simp [edge]
  have mid (j : ℕ) (hj : j < n) : edge (j+1) = x j := by simp [edge,show j+1 ≤ n by omega]
  have interval (j : ℕ) : 0 ≤ edge j ∧ edge j ≤ 1 := by
    cases j with
    | zero => simp [zero]
    | succ j =>
      by_cases h : j < n
      · rw [mid j h]; exact ⟨(inside j h).1.le,(inside j h).2.le⟩
      · simp [edge,show ¬ j+1 ≤ n by omega]
  have ord (j : ℕ) (hj : j ≤ n) : edge j < edge (j+1) := by
    cases j with
    | zero => rw [zero,mid 0 hn]; exact (inside 0 hn).1
    | succ i =>
      rw [mid i (by omega)]
      rcases lt_or_eq_of_le hj with h | h
      · rw [mid _ h]; exact inc i h
      · rw [h,last]; exact (inside i (by omega)).2
  have previous (i : ℕ) (hi : i < n) :
      (-1:ℝ)^(n+(i+1))*p.eval (edge (i+1)) < 0 := by
    rw [mid i hi,← Nat.add_assoc,pow_succ]
    linarith [signs i hi]
  have diff (j : ℕ) (hj : j ≤ n) :
      0 < (-1:ℝ)^(n+j) * (p.eval (edge (j+1))-p.eval (edge j)) := by
    rw [mul_sub]
    rcases lt_or_eq_of_le hj with h | rfl
    · rw [mid j h]
      cases j with
      | zero => simpa [zero,p0] using signs 0 h
      | succ i => linarith [signs (i+1) h,previous i (by omega)]
    · rw [last,p1,mul_zero,zero_sub,neg_pos]
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact previous i (by omega)
  have mean (j : ℕ) : ∃ s : ℝ, j ≤ n →
      s ∈ Ioo (edge j) (edge (j+1)) ∧
      p.derivative.eval s = (p.eval (edge (j+1))-p.eval (edge j))/(edge (j+1)-edge j) := by
    by_cases hj : j ≤ n
    · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun z => p.eval z)
        (fun z => p.derivative.eval z) (ord j hj) p.continuous.continuousOn (fun z _ => p.hasDerivAt z)
      exact ⟨s,fun _ => ⟨hs,he⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose s h using mean
  have ins (j : ℕ) (hj : j ≤ n) : s j ∈ Ioo (0:ℝ) 1 :=
    ⟨(interval j).1.trans_lt (h j hj).1.1,(h j hj).1.2.trans_le (interval (j+1)).2⟩
  refine ⟨s,fun j hj => ins j (by omega),fun j hj =>
    (h j (by omega)).1.2.trans (h (j+1) (by omega)).1.1,?_⟩
  intro j hj
  have hd : 0 < (-1:ℝ)^(n+j)*p.derivative.eval (s j) := by
    rw [(h j (by omega)).2,← mul_div_assoc]
    exact div_pos (diff j (by omega)) (sub_pos.mpr (ord j (by omega)))
  have hh := ins j (by omega)
  have hw : 0 < -(s j * (s j * (s j-1))) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg hh.1 (mul_neg_of_pos_of_neg hh.1 (sub_neg.mpr hh.2)))
  simp only [mobiusEuler,eval_mul,eval_X,eval_sub,eval_one,show n+1+j = (n+j)+1 by omega,pow_succ]
  convert mul_pos hw hd using 1; ring

private theorem mobius_zero_oscillates (n : ℕ) (hn : 0 < n) :
    Oscillates (mobiusPair 0 n).1 n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => 1/2,by intro j hj; norm_num,by omega,?_⟩
      intro j hj
      have h : j=0 := by omega
      subst j
      norm_num [mobiusPair,mobiusEuler]
    | succ t =>
      have z : (mobiusPair 0 (t+1)).2 = (mobiusPair 0 (t+1)).1 := by simp [mobiusPair]
      change Oscillates (X * mobiusEuler (mobiusPair 0 (t+1)).2) (t+1+1)
      rw [z]
      exact oscillates_step (by omega) (ih (by omega)) (by simp [mobiusPair,mobiusEuler])
        (by simp [mobiusPair,mobiusEuler])

private theorem pencil_eval_continuous_parameter (N : ℕ) (x : ℝ) :
    Continuous (fun c : ℝ => (pencil N c).eval x) := by
  simp only [pencil_eq_sum,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_sub,eval_one,eval_X]
  fun_prop

/-- The complete N-1 distinct negative roots persist for all spectral
parameters sufficiently close to zero, for each fixed positive order. -/
theorem pencil_negative_count_near_zero {N : ℕ} (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, |c| < ε →
      ∃ root : Fin (N-1) → ℝ, Function.Injective root ∧
        ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  obtain ⟨s,ins,inc,signs⟩ := mobius_zero_oscillates N hN
  let x (j : ℕ) : ℝ := 1-1/s j
  have hx (j : ℕ) (hj : j < N) : x j < 0 :=
    sub_neg.mpr ((one_lt_div (ins j hj).1).mpr (by simpa using (ins j hj).2))
  have hi (j : ℕ) (hj : j+1 < N) : x j < x (j+1) :=
    sub_lt_sub_left (one_div_lt_one_div_of_lt (ins j (by omega)).1 (inc j hj)) _
  have atZero (j : ℕ) (hj : j < N) : 0 < -((-1:ℝ)^(N+j))*(pencil N 0).eval (x j) := by
    have eq := mobiusPair_eval hN 0 (x j) (s j) (by
      dsimp only [x]; rw [sub_sub_cancel,div_mul_cancel₀ _ (ins j hj).1.ne'])
    simp only [coe_aeval_eq_eval] at eq
    have hh := mul_pos (pow_pos (by linarith [hx j hj] : 0 < 1-x j) (2*N+1)) (signs j hj)
    have he : 0 < x j*((-1:ℝ)^(N+j)*(pencil N 0).eval (x j)) := by
      rw [mul_left_comm,eq,mul_left_comm]
      exact hh
    have : (-1:ℝ)^(N+j)*(pencil N 0).eval (x j) < 0 :=
      ((mul_pos_iff.mp he).resolve_left (fun h => (hx j hj).not_gt h.1)).2
    simpa only [neg_mul,neg_pos] using this
  have near : ∀ᶠ c : ℝ in 𝓝 0, ∀ j : Fin N,
      0 < -((-1:ℝ)^(N+j.val))*(pencil N c).eval (x j) := by
    apply Filter.eventually_all.mpr
    intro j
    have ht : Continuous (fun c : ℝ => -((-1:ℝ)^(N+j.val))*(pencil N c).eval (x j)) :=
      continuous_const.mul (pencil_eval_continuous_parameter N (x j))
    exact ht.continuousAt.tendsto.eventually (eventually_gt_nhds (atZero j j.isLt))
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨ε,hε,?_⟩
  intro c hc
  have allSigns := ball (show c ∈ Metric.ball (0:ℝ) ε by simpa [Real.dist_eq] using hc)
  let pts (j : Fin (N-1+1)) := x j.val
  have H (j : Fin (N-1)) : pts j.castSucc < pts j.succ ∧
      (pencil N c).eval (pts j.castSucc)*(pencil N c).eval (pts j.succ) < 0 := by
    have hh := j.isLt
    refine ⟨hi j.val (by omega),?_⟩
    have h := mul_pos (allSigns ⟨j.val,by omega⟩) (allSigns ⟨j.val+1,by omega⟩)
    dsimp only at h
    rw [mul_mul_mul_comm,neg_mul_neg,← pow_add] at h
    have odd : Odd (N+j.val+(N+(j.val+1))) := ⟨N+j.val,by omega⟩
    rw [odd.neg_one_pow,neg_one_mul,neg_pos] at h
    exact h
  obtain ⟨r,hr,he⟩ := roots_in_brackets pts H
  exact ⟨r,hr.injective,fun j => ⟨(he j).1.2.trans (hx (j.val+1) (by have := j.isLt; omega)),(he j).2⟩⟩

end GLZ
