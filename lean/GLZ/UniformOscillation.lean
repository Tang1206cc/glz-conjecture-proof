module

public import GLZ.DiscretePeak
public import GLZ.NodeBounds
public import GLZ.SeriesEvaluation
public import GLZ.Certificates

/-! An unbounded negative-root lower bound uniform over the whole nonnegative
spectral half-line. Each fixed number of alternating tests works simultaneously
for all parameters at sufficiently high orders. -/

@[expose] public section

namespace GLZ

open Filter Polynomial DiscretePeak NodeBounds
open scoped Topology

private theorem peak_sign {N j : ℕ} (hN : 0 < N) (hj : 0 < j)
    (hs : Summable (fun m : ℕ => Real.exp m * ratio j m^N))
    (ht : (∑' m : ℕ, Real.exp m * ratio j m^N) < 1) {c : ℝ} (hc : 0 ≤ c) :
    0 < (-1:ℝ)^(j+1)*(pencil N c).eval (-(base j)^N) := by
  let r := (base j)^N
  let A := amp j j
  let U := fib c N
  let W := U*A^N
  let t (m : ℕ) := value c N m*(-r)^m
  let off (m : ℕ) := if m=j then 0 else t m
  have bp := (base_mem hj).1
  have rp : 0 < r := pow_pos bp _
  have ap : 0 < A := amp_pos hj
  have wp : 0 < W := mul_pos (fib_pos hc _) (pow_pos ap _)
  have scale (m : ℕ) : W*(Real.exp m*(amp j m/A)^N) = U*(m:ℝ)^N*Real.exp m*r^m := by
    dsimp only [W,r]
    rw [div_pow]
    field_simp [ap.ne']
    simp only [amp,mul_pow,pow_right_comm (base j) N m]
    ring
  have bnd (m : ℕ) : ‖off m‖ ≤ W*(Real.exp m*ratio j m^N) := by
    by_cases eq : m=j
    · simp only [off,ratio,eq,↓reduceIte,norm_zero,zero_pow hN.ne',mul_zero,le_refl]
    · obtain ⟨lo,up⟩ := uniform_envelope hc N m
      have nonneg := (mul_nonneg (fib_pos hc N).le (pow_nonneg (Nat.cast_nonneg m) N)).trans lo
      simp only [ratio,off,eq,↓reduceIte,← show A = amp j j from rfl,scale,
        t,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_pos rp,abs_of_nonneg nonneg]
      exact mul_le_mul_of_nonneg_right up (pow_nonneg rp.le _)
  have major := hs.mul_left W
  have so : Summable off := major.of_norm_bounded bnd
  have absTail : |∑' m, off m| < W := by
    calc |∑' m, off m| ≤ ∑' m, ‖off m‖ :=
           norm_tsum_le_tsum_norm (major.of_nonneg_of_le (fun _ => norm_nonneg _) bnd)
         _ ≤ ∑' m : ℕ, W*(Real.exp m*ratio j m^N) :=
           (major.of_nonneg_of_le (fun _ => norm_nonneg _) bnd).tsum_le_tsum bnd major
         _ = W*(∑' m : ℕ, Real.exp m*ratio j m^N) := tsum_mul_left
         _ < W := by simpa only [mul_one] using mul_lt_mul_of_pos_left ht wp
  have raw : HasSum t (t j + ∑' m, off m) := by
    convert (hasSum_ite_eq j (t j)).add so.hasSum using 1
    ext m
    by_cases eq : m=j <;> simp [off,eq]
  have center : W ≤ (-1:ℝ)^j*t j := by
    have id : (-1:ℝ)^j*t j = value c N j*r^j := by
      dsimp only [t]
      rw [show -r = (-1:ℝ)*r by ring,mul_pow]
      calc _ = ((-1:ℝ)*(-1))^j*(value c N j*r^j) := by rw [mul_pow]; ring
           _ = _ := by norm_num
    rw [id]
    have lo := mul_le_mul_of_nonneg_right (uniform_envelope hc N j).1 (pow_nonneg rp.le j)
    simpa only [W,U,A,amp,r,mul_pow,pow_right_comm (base j) j N,mul_assoc] using lo
  have pos : 0 < (-1:ℝ)^j*(t j+∑' m,off m) := by
    have l := neg_abs_le ((-1:ℝ)^j*(∑' m,off m))
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at l
    rw [mul_add]
    linarith
  have E : (1+r)^(2*N+1)*(t j+∑' m,off m) = (-r)*(pencil N c).eval (-r) := by
    simpa only [sub_neg_eq_add] using pencil_evaluation_from_nodes hN raw
  have hpos := mul_pos (pow_pos (show 0<1+r by linarith) (2*N+1)) pos
  have hres : 0 < r*((-1:ℝ)^(j+1)*(pencil N c).eval (-r)) := by
    rw [pow_succ]
    calc 0 < (1+r)^(2*N+1)*((-1:ℝ)^j*(t j+∑' m,off m)) := hpos
         _ = r*((-1:ℝ)^j*(-1)*(pencil N c).eval (-r)) := by
           rw [mul_left_comm,E]; ring
  exact pos_of_mul_pos_right hres rp.le

theorem pencil_negative_count_of_small_tails {K N : ℕ} (hn : 0 < N)
    (h : ∀ j : Fin (K+1), Summable (fun m : ℕ => Real.exp m*ratio (j.val+1) m^N) ∧
      (∑' m : ℕ, Real.exp m*ratio (j.val+1) m^N) < 1) {c : ℝ} (hc : 0 ≤ c) :
    ∃ root : Fin K → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  have signs (j : Fin (K+1)) : 0 < (-1:ℝ)^(j.val+1+1)*(pencil N c).eval (-(base (j.val+1))^N) :=
    peak_sign hn (Nat.zero_lt_succ _) (h j).1 (h j).2 hc
  let p := (pencil N c).comp (-X)
  let pts (j : Fin (K+1)) := (base (j.val+1))^N
  have good (j : Fin K) : pts j.castSucc < pts j.succ ∧
      p.eval (pts j.castSucc)*p.eval (pts j.succ) < 0 := by
    refine ⟨pow_lt_pow_left₀ (base_lt (Nat.lt_succ_self (j.val+1))) (base_mem (by omega : 0<j.val+1)).1.le hn.ne',?_⟩
    have hp := mul_pos (signs j.castSucc) (signs j.succ)
    rw [mul_mul_mul_comm,← pow_add] at hp
    have odd : Odd (j.castSucc.val+1+1+(j.succ.val+1+1)) := ⟨j.val+2,by simp; omega⟩
    rw [odd.neg_one_pow,neg_one_mul,neg_pos] at hp
    simpa only [p,pts,eval_comp,eval_neg,eval_X] using hp
  obtain ⟨r,hr,inside⟩ := roots_in_brackets pts good
  refine ⟨fun j => -r j,fun i j he => hr.injective (neg_injective he),?_⟩
  intro j
  exact ⟨neg_lt_zero.mpr ((pow_pos (base_mem (Nat.zero_lt_succ j.val)).1 N).trans (inside j).1.1),
    by simpa [p] using (inside j).2⟩

/-- For any prescribed K, every sufficiently high order has at least K
distinct strictly negative roots, uniformly for all nonnegative c. -/
theorem pencil_negative_count_eventually (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ c : ℝ, 0 ≤ c →
      ∃ root : Fin K → ℝ, Function.Injective root ∧
        ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  have all := Filter.eventually_all.mpr (fun j : Fin (K+1) => negligible (Nat.zero_lt_succ j.val))
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (all.and (eventually_gt_atTop 0))
  exact ⟨N₀,fun N hn c hc => pencil_negative_count_of_small_tails (h N hn).2 (h N hn).1 hc⟩

end GLZ
