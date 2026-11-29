module

public import GLZ.PositiveAirySigns
public import GLZ.AiryPhaseGap

/-! The four verified Airy signs yield four disjoint intervals immediately
after the turn and leave only the saddle probes for the complete count. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set GLZ.AirySeries

theorem positive_roots_of_saddle_probe_signs {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c)
    (saddle : let s := sigma c; let A := turnIntegral s
      ∀ j, 5 ≤ j → j < N/2 → 0 < (-1:ℝ)^j*(pencil N c).eval
        (physical c (saddleAngle A s (saddleTarget N j)))) :
    ∃ root : Fin (N/2) → ℝ, Function.Injective root ∧
      ∀ j, turn c < root j ∧ (pencil N c).eval (root j) = 0 :=
  positive_roots_of_fixed_probe_signs hN hc (positive_airy_probe_sign hN hc) saddle

theorem four_positive_roots_beyond_turn {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ root : Fin 4 → ℝ, Function.Injective root ∧
      ∀ j, turn c < root j ∧ (pencil N c).eval (root j) = 0 := by
  let s := sigma c
  let A := turnIntegral s
  let a (i : Fin 4) := airyAngle A s (N+1) ((coordinate i)^3)
  let point : Fin 5 → ℝ := Fin.cons (turn c) (fun i => physical c (a i))
  have hs : s ∈ Ioo (0:ℝ) 1 := sigma_mem hc
  have hA : 0 < A := turnIntegral_pos hs
  have hp (i : Fin 4) : a i ∈ Ioo (0:ℝ) (Real.pi/2) :=
    (airyAngle_spec hA hs.1.le (by positivity) (pow_pos (coordinate_pos i) _)).1
  have tp : 0 < turn c := by unfold turn; positivity
  have phys : StrictMonoOn (physical c) (Ico (0:ℝ) (Real.pi/2)) := by
    intro x hx y hy hxy
    have yp := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hy.1,Real.pi_pos],hy.2⟩
    have q := Real.strictAntiOn_cos ⟨hx.1,by linarith only [hx.2,Real.pi_pos]⟩
      ⟨hy.1,by linarith only [hy.2,Real.pi_pos]⟩ hxy
    unfold physical
    exact div_lt_div_of_pos_left tp (pow_pos yp _) (pow_lt_pow_left₀ q yp.le (by decide))
  have coordinate_mono : StrictMono coordinate := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> norm_num [coordinate,coordinateQ]
  have am : StrictMono a := by
    intro i j h
    apply airyAngle_increases hA hs.1.le (by positivity)
    · exact pow_pos (coordinate_pos i) _
    · exact pow_pos (coordinate_pos j) _
    · exact pow_lt_pow_left₀ (coordinate_mono h) (coordinate_pos i).le (by decide)
  have step (j : Fin 4) : point j.castSucc < point j.succ := by
    refine Fin.cases ?_ (fun i => ?_) j
    · change turn c < physical c (a 0)
      have h := phys (show (0:ℝ) ∈ Ico 0 (Real.pi/2) from ⟨le_rfl,Real.pi_div_two_pos⟩)
        ⟨(hp 0).1.le,(hp 0).2⟩ (hp 0).1
      simpa only [physical,Real.cos_zero,one_pow,div_one] using h
    · change physical c (a i.castSucc) < physical c (a i.succ)
      exact phys ⟨(hp i.castSucc).1.le,(hp i.castSucc).2⟩ ⟨(hp i.succ).1.le,(hp i.succ).2⟩
        (am Fin.castSucc_lt_succ)
  have sign (j : Fin 5) : 0 < (-1:ℝ)^j.val*(pencil N c).eval (point j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [point,Fin.cons_zero,Fin.val_zero,pow_zero,one_mul] using
        pencil_pos_through_turn (by omega : 0 < N) hc tp.le le_rfl
    · exact positive_airy_probe_sign hN hc i
  have ordered : StrictMono point := Fin.strictMono_iff_lt_succ.mpr step
  obtain ⟨root,inj,loc⟩ := roots_in_brackets point (fun j => ⟨step j,by
    have h := mul_pos (sign j.castSucc) (sign j.succ)
    rw [mul_mul_mul_comm,← pow_add] at h
    have odd : Odd (j.castSucc.val+j.succ.val) := ⟨j.val,by
      simp only [Fin.val_castSucc,Fin.val_succ]
      omega⟩
    rwa [odd.neg_one_pow,neg_one_mul,neg_pos] at h⟩)
  refine ⟨root,inj.injective,fun j => ⟨?_,(loc j).2⟩⟩
  exact (show turn c = point 0 from rfl) ▸
    (ordered.monotone (Fin.zero_le j.castSucc)).trans_lt (loc j).1.1

end GLZ.PositivePhase
