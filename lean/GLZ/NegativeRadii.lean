module

public import GLZ.NegativeClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Sqrt

/-! The two families of negative-axis probes in the manuscript have a strict
interface. Only estimates of the actual polynomial values at these radii are
needed to obtain the full negative root count. -/

@[expose] public section

namespace GLZ.NegativeClock

open Set Real Polynomial

def cut (N : ℕ) : ℕ := N.sqrt/2

noncomputable def shape (N : ℕ) : ℝ := N + 1/2

noncomputable def angle (M j : ℝ) : ℝ := Real.pi*j/M

noncomputable def reading (M j : ℝ) : ℝ :=
  -Real.pi * (Real.cos (angle M j)/Real.sin (angle M j))

theorem angle_mem {M j : ℝ} (hj : j ∈ Ioo 0 M) : angle M j ∈ Ioo 0 Real.pi := by
  have hM : 0 < M := hj.1.trans hj.2
  exact ⟨div_pos (mul_pos Real.pi_pos hj.1) hM,
    (div_lt_iff₀ hM).mpr (mul_lt_mul_of_pos_left hj.2 Real.pi_pos)⟩

theorem reading_strictMono (M : ℝ) : StrictMonoOn (reading M) (Ioo 0 M) := by
  intro i hi j hj hij
  have hM : 0 < M := hi.1.trans hi.2
  have hai := angle_mem hi
  have haj := angle_mem hj
  have hij' : angle M i < angle M j := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij Real.pi_pos) hM
  have delta := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hij') (by linarith [hai.1,haj.2])
  rw [Real.sin_sub] at delta
  apply mul_lt_mul_of_neg_left _ (neg_lt_zero.mpr Real.pi_pos)
  exact (div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi haj.1 haj.2)
    (Real.sin_pos_of_pos_of_lt_pi hai.1 hai.2)).mpr (by linarith)

private theorem reading_lower {M j : ℝ} (hj : 0 < j) (hhalf : 2*j < M) :
    -(M/j) < reading M j := by
  have hM : 0 < M := by linarith
  have hθ := angle_mem (M := M) (j := j) ⟨hj,by linarith⟩
  have hh : angle M j < Real.pi/2 := (div_lt_iff₀ hM).mpr (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hhalf)])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hθ.1],hh⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht := Real.lt_tan hθ.1 hh
  rw [Real.tan_eq_sin_div_cos] at ht
  have hw := (lt_div_iff₀ hcos).mp ht
  have ha : angle M j * M = Real.pi*j := div_mul_cancel₀ _ hM.ne'
  unfold reading
  have H : Real.pi*(Real.cos (angle M j)/Real.sin (angle M j)) < M/j := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hsin hj]
    nlinarith [mul_lt_mul_of_pos_right hw hM]
  linarith

theorem cut_bounds {N : ℕ} (hN : 400 ≤ N) :
    10 ≤ cut N ∧ 4*(cut N)^2 ≤ N := by
  have h20 : 20 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h : 2*(cut N) ≤ Nat.sqrt N := by unfold cut; omega
  have hl := Nat.mul_self_le_mul_self h
  have hr := Nat.sqrt_le N
  exact ⟨by unfold cut; omega,by nlinarith⟩

noncomputable def small (N : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(N:ℝ)/j)/normalizer a

private theorem small_pos (N j : ℕ) (a : ℝ) : 0 < small N a j :=
  div_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem small_increases {N i j : ℕ} (hN : 0 < N) (hi : 0 < i) (hij : i < j) (a : ℝ) :
    small N a i < small N a j := by
  apply div_lt_div_of_pos_right _ (Real.exp_pos _)
  apply Real.exp_lt_exp.mpr
  have h₁ : (0:ℝ) < i := by exact_mod_cast hi
  have h₂ : (0:ℝ) < j := by exact_mod_cast (hi.trans hij)
  apply (div_lt_div_iff₀ h₁ h₂).mpr
  have hv : (0:ℝ) < N := by exact_mod_cast hN
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  nlinarith [mul_pos hv (sub_pos.mpr hij')]

private theorem interface {N : ℕ} (hN : 400 ≤ N) {a : ℝ} (ha : 1 < a) :
    small N a (cut N) < radius a (by linarith) (reading (shape N) ((cut N : ℝ)+1)) := by
  let l : ℝ := cut N
  have hcut := cut_bounds hN
  have hl : 10 ≤ l := by dsimp only [l]; exact_mod_cast hcut.1
  have hquad : 4*l^2 ≤ (N:ℝ) := by dsimp only [l]; exact_mod_cast hcut.2
  have hN' : (400:ℝ) ≤ N := by exact_mod_cast hN
  have hM : 2*(l+1) < shape N := by unfold shape; nlinarith [sq_nonneg (l-1)]
  have hgap : 1 + shape N/(l+1) < (N:ℝ)/l := by
    unfold shape
    field_simp (disch := positivity)
    nlinarith [sq_nonneg (l-1)]
  have hK := normalizer_ge_one ha.le
  have hs1 : small N a (cut N) ≤ 1 := by
    apply (div_le_one (Real.exp_pos _)).mpr
    exact ((Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_cast; omega)
      (Nat.cast_nonneg _)))).trans hK
  have hs := small_pos N (cut N) a
  have hlog : Real.log (normalizer a * small N a (cut N)) = -(N:ℝ)/l := by
    rw [small,mul_comm (normalizer a),div_mul_cancel₀ _ (show normalizer a ≠ 0 from (Real.exp_pos _).ne'),Real.log_exp]
  have hbound := (correction_bounds (by linarith : 0 < a) hs.le).2.trans hs1
  have hclock : clock a (small N a (cut N)) < -(shape N/(l+1)) := by
    unfold clock
    rw [hlog,neg_div]
    linarith
  have hread := reading_lower (show 0 < l+1 by linarith) hM
  have hrad := radius_spec (by linarith : 0 < a) (reading (shape N) (l+1))
  apply ((clock_strictMono (by linarith : 0 < a)).lt_iff_lt hs hrad.1).mp
  rw [hrad.2]
  exact hclock.trans hread

/-- Positive radius of probe j (indices 1 through N). -/
noncomputable def probe (N : ℕ) (a : ℝ) (ha : 1 < a) (j : ℕ) : ℝ :=
  if j ≤ cut N then small N a j else radius a (by linarith) (reading (shape N) j)

theorem probe_pos (N j : ℕ) {a : ℝ} (ha : 1 < a) : 0 < probe N a ha j := by
  unfold probe
  split
  · exact small_pos .. 
  · exact (radius_spec ..).1

theorem probe_succ {N j : ℕ} (hN : 400 ≤ N) (hj : 0 < j) (hjN : j < N)
    {a : ℝ} (ha : 1 < a) : probe N a ha j < probe N a ha (j+1) := by
  by_cases hsmall : j+1 ≤ cut N
  · simpa only [probe,show j ≤ cut N by omega,hsmall,↓reduceIte] using
      small_increases (by omega : 0 < N) hj (Nat.lt_succ_self j) a
  by_cases hfirst : j ≤ cut N
  · have eq : j = cut N := by omega
    subst j
    simpa only [probe,le_refl,↓reduceIte,Nat.not_succ_le_self,Nat.cast_add_one] using interface hN ha
  simp only [probe,hfirst,hsmall,↓reduceIte,Nat.cast_add_one]
  have h₁ : 0 < (j:ℝ) := by exact_mod_cast hj
  have h₂ : (j:ℝ)+1 ≤ N := by exact_mod_cast hjN
  exact radius_strictMono _ (reading_strictMono _ ⟨h₁,by unfold shape; linarith⟩
    ⟨by linarith,by unfold shape; linarith⟩ (by linarith))

/-- The N explicit radii yield N-1 distinct negative roots as soon as the
manuscript's strict sign inequalities at those specific points are established. -/
theorem negative_roots_of_probe_signs {N : ℕ} (hN : 400 ≤ N) {a c : ℝ} (ha : 1 < a)
    (hs : ∀ j : ℕ, 1 ≤ j → j ≤ N →
      0 < (-1:ℝ)^(j+1)*(pencil N c).eval (-(probe N a ha j))) :
    ∃ root : Fin (N-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  let q := (pencil N c).comp (-X)
  let points (j : Fin (N-1+1)) := probe N a ha (j.val+1)
  have brackets (j : Fin (N-1)) : points j.castSucc < points j.succ ∧
      q.eval (points j.castSucc) * q.eval (points j.succ) < 0 := by
    have hj := j.isLt
    refine ⟨probe_succ (j := j.val+1) hN (by omega) (by omega) ha,?_⟩
    have s := hs (j.val+1) (by omega) (by omega)
    have t := hs (j.val+2) (by omega) (by omega)
    have hprod := mul_pos s t
    rw [mul_mul_mul_comm] at hprod
    have hpar : (-1:ℝ)^(j.val+1+1)*(-1:ℝ)^(j.val+2+1) = -1 := by
      rw [← pow_add]
      have he : Odd (j.val+1+1+(j.val+2+1)) := ⟨j.val+2,by omega⟩
      exact he.neg_one_pow
    rw [hpar,neg_one_mul,neg_pos] at hprod
    simpa only [q,points,eval_comp,eval_neg,eval_X,Fin.val_castSucc,Fin.val_succ] using hprod
  obtain ⟨r,hr,he⟩ := roots_in_brackets points brackets
  refine ⟨fun j => -r j,fun i j hij => hr.injective (neg_injective hij),?_⟩
  intro j
  refine ⟨neg_lt_zero.mpr ((probe_pos N (j.val+1) ha).trans (he j).1.1),?_⟩
  simpa [q] using (he j).2

end GLZ.NegativeClock
