module

public import GLZ.PoissonOddSign
public import GLZ.FirstProbeSigns

/-! Join the initial negative-axis probes to the full logarithmic Fourier
window and count the distinct roots between the resulting probes. -/

@[expose] public section

namespace GLZ.NegativeClock

open Complex Polynomial Set GLZ.WaveNodes

noncomputable def fourierIndex (N : ℕ) : ℝ :=
  shape N*Real.arctan (Real.pi/Real.log (16*(N:ℝ)))/Real.pi

/-- The last index determined by the uniform Fourier window. -/
noncomputable def fourierLast (N : ℕ) : ℕ := ⌊fourierIndex N⌋₊

private theorem reading_at_fourier_index {N : ℕ} (hN : 400 ≤ N) :
    fourierIndex N ∈ Ioo (0:ℝ) (shape N) ∧
      reading (shape N) (fourierIndex N) = -Real.log (16*(N:ℝ)) ∧ fourierIndex N ≤ N := by
  let M := shape N
  let L := Real.log (16*(N:ℝ))
  let β := Real.arctan (Real.pi/L)
  let J := fourierIndex N
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have Lp : 0 < L := Real.log_pos (by linarith)
  have mp : 0 < M := by dsimp [M,shape]; positivity
  have b0 : 0 < β := Real.arctan_pos.mpr (div_pos Real.pi_pos Lp)
  have b1 : β < Real.pi/2 := Real.arctan_lt_pi_div_two _
  have jp : 0 < J := div_pos (mul_pos mp b0) Real.pi_pos
  have near : J < M/2 := by
    apply (div_lt_iff₀ Real.pi_pos).mpr
    have h := mul_lt_mul_of_pos_left b1 mp
    dsimp only [J,fourierIndex,β,M,L] at *
    nlinarith only [h]
  have a : angle M J = β := by
    dsimp only [angle,J,fourierIndex]
    change Real.pi*(M*β/Real.pi)/M = β
    field_simp [mp.ne',Real.pi_pos.ne']
  have cs : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],b1⟩
  have sn : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi b0 (by linarith [Real.pi_pos])
  have tan : Real.sin β/Real.cos β = Real.pi/L := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  have q : Real.sin β*L = Real.pi*Real.cos β := (div_eq_div_iff cs.ne' Lp.ne').mp tan
  have E : reading M J = -L := by
    rw [reading,a]
    field_simp [sn.ne']
    linarith [q]
  refine ⟨⟨jp,by linarith⟩,E,?_⟩
  dsimp [M,shape] at near
  linarith

theorem fourierLast_le {N : ℕ} (hN : 400 ≤ N) : fourierLast N ≤ N :=
  Nat.floor_le_of_le (reading_at_fourier_index hN).2.2

private theorem in_fourier_window {N j : ℕ} (hN : 400 ≤ N) (hlo : cut N < j)
    (hi : j ≤ fourierLast N) {a : ℝ} (ha : 1 < a) :
    Real.log (16*(N:ℝ)) ≤ logScale a (probe N a ha j) := by
  let r := probe N a ha j
  let M := shape N
  obtain ⟨mem,eq,_⟩ := reading_at_fourier_index hN
  have rank : (j:ℝ) ≤ fourierIndex N :=
    (by exact_mod_cast hi : (j:ℝ) ≤ fourierLast N).trans (Nat.floor_le mem.1.le)
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have HC := (reading_strictMono M).monotoneOn ⟨jp,rank.trans_lt mem.2⟩ mem rank
  rw [eq] at HC
  have E : clock a r = reading M j := by
    dsimp only [r,M,probe]
    rw [ite_eq_right (not_le.mpr hlo)]
    exact (radius_spec _ _).2
  rw [← E] at HC
  change Real.log (16*(N:ℝ)) ≤ logScale a r
  have cor := (correction_bounds (by linarith : 0 < a) (probe_pos N j ha).le).1
  unfold clock at HC
  unfold logScale
  linarith

private theorem prefix_brackets {N K : ℕ} (hN : 400 ≤ N) (Kpos : 0 < K) (KN : K ≤ N)
    {a c : ℝ} (ha : 1 < a)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ K → 0 < (-1:ℝ)^(j+1)*(pencil N c).eval (-(probe N a ha j))) :
    ∃ root : Fin (K-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  let p := pencil N c
  let q := p.comp (-X)
  let t (j : Fin (K-1+1)) := probe N a ha (j.val+1)
  have brackets (j : Fin (K-1)) : t j.castSucc < t j.succ ∧ q.eval (t j.castSucc)*q.eval (t j.succ) < 0 := by
    have ji := j.isLt
    refine ⟨probe_succ (j := j.val+1) hN (by omega) (by omega) ha,?_⟩
    have pos := mul_pos (hs (j.val+1) (by omega) (by omega)) (hs (j.val+2) (by omega) (by omega))
    rw [mul_mul_mul_comm,← pow_add,
      (show Odd (j.val+1+1+(j.val+2+1)) from ⟨j.val+2,by omega⟩).neg_one_pow,
      neg_one_mul,neg_pos] at pos
    simpa only [q,p,t,eval_comp,eval_neg,eval_X,Fin.val_castSucc,Fin.val_succ] using pos
  obtain ⟨f,inj,roots⟩ := roots_in_brackets t brackets
  refine ⟨fun j => -f j,fun i j eq => inj.injective (neg_injective eq),fun j => ⟨?_,?_⟩⟩
  · exact neg_lt_zero.mpr ((probe_pos N (j.val+1) ha).trans (roots j).1.1)
  · simpa [q,p] using (roots j).2

/-- The two near-origin arguments give the stated distinct negative roots
for every positive spectral parameter. -/
theorem pencil_has_fourier_prefix_roots {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ root : Fin (max (cut N) (fourierLast N)-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  obtain ⟨a,⟨ha,rfl⟩,_⟩ := parameter hc
  let K := max (cut N) (fourierLast N)
  have cut10 := (cut_bounds hN).1
  have cutN : cut N ≤ N := by nlinarith [(cut_bounds hN).2]
  have Kn : K ≤ N := max_le cutN (fourierLast_le hN)
  have Kp : 0 < K := (show 0 < cut N by omega).trans_le (le_max_left _ _)
  apply prefix_brackets hN Kp Kn ha
  intro j hj hjK
  by_cases h : j ≤ cut N
  · exact GLZ.FirstProbe.first_probe_sign hN hj h ha
  · have q : j ≤ fourierLast N := (le_max_iff.mp hjK).resolve_left h
    exact fourier_probe_sign hN (lt_of_not_ge h) (hjK.trans Kn) ha
      (in_fourier_window hN (lt_of_not_ge h) q ha)

end GLZ.NegativeClock
