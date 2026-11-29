module

public import GLZ.SaddlePhase
public import GLZ.Assembly
import Mathlib.Analysis.Real.Pi.Bounds

/-! From the positive-axis Airy and saddle locations to disjoint, physically
ordered real intervals. The sign estimates in P1 and P2 remain explicit. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set Polynomial

noncomputable def turn (c : ℝ) := 1+1/(4*c)

noncomputable def physical (c b : ℝ) := turn c/(Real.cos b)^2

private theorem physical_increases {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (physical c) (Ico (0:ℝ) (Real.pi/2)) := by
  intro x hx y hy hxy
  have ct : Real.cos y < Real.cos x := Real.strictAntiOn_cos ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩
    ⟨hy.1,by linarith [hy.2,Real.pi_pos]⟩ hxy
  have cy := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
  apply div_lt_div_of_pos_left (show 0 < turn c by unfold turn; positivity) (sq_pos_of_pos cy)
  nlinarith [mul_pos (sub_pos.mpr ct) (add_pos cy (cy.trans ct))]

noncomputable def airyAngle (A s m u : ℝ) := Real.arccos (Classical.epsilon fun v =>
  v ∈ Ioo (0:ℝ) 1 ∧ airyCube A s m v = u)

theorem airyAngle_spec {A s m u : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hm : 0 < m) (hu : 0 < u) :
    airyAngle A s m u ∈ Ioo (0:ℝ) (Real.pi/2) ∧
    airyCube A s m (Real.cos (airyAngle A s m u)) = u := by
  obtain ⟨hv,eq⟩ := Classical.epsilon_spec (airy_unique hA hs hm hu).exists
  refine ⟨⟨Real.arccos_pos.mpr hv.2,Real.arccos_lt_pi_div_two.mpr hv.1⟩,?_⟩
  rwa [airyAngle,Real.cos_arccos (by linarith [hv.1]) hv.2.le]

theorem airyAngle_increases {A s m : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hm : 0 < m) :
    StrictMonoOn (airyAngle A s m) (Ioi 0) := by
  intro x hx y hy hxy
  obtain ⟨bx,ex⟩ := airyAngle_spec hA hs hm hx
  obtain ⟨by',ey⟩ := airyAngle_spec hA hs hm hy
  have mem {b : ℝ} (hb : b ∈ Ioo (0:ℝ) (Real.pi/2)) : Real.cos b ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩,
      by simpa only [Real.cos_zero] using (Real.strictAntiOn_cos
        (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
        ⟨hb.1.le,by linarith [hb.2,Real.pi_pos]⟩ hb.1)⟩
  have coslt : Real.cos (airyAngle A s m y) < Real.cos (airyAngle A s m x) :=
    ((airy_decreases hA hs hm).lt_iff_gt (mem bx) (mem by')).mp (by rwa [ex,ey])
  exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by'.1.le,by linarith [by'.2,Real.pi_pos]⟩
    ⟨bx.1.le,by linarith [bx.2,Real.pi_pos]⟩).mp coslt

noncomputable def saddleAngle (A s θ : ℝ) := Classical.epsilon fun b =>
  b ∈ Ioo (0:ℝ) (Real.pi/2) ∧ phase A s b = θ

theorem saddleAngle_spec {A s θ : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hθ : θ ∈ Ioo (0:ℝ) (Real.pi/2)) :
    saddleAngle A s θ ∈ Ioo (0:ℝ) (Real.pi/2) ∧ phase A s (saddleAngle A s θ) = θ :=
  Classical.epsilon_spec (phase_unique hA hs hθ).exists

/-- j runs outwards, so j=5 corresponds to the first saddle index d-5. -/
noncomputable def saddleTarget (N j : ℕ) : ℝ :=
  Real.pi*((N/2:ℕ)-(j:ℝ)+(N%2:ℕ)/2)/((N:ℝ)+1/2)

theorem saddleTarget_mem {N j : ℕ} (hj : 1 ≤ j) (hjN : j < N/2) :
    saddleTarget N j ∈ Ioo (0:ℝ) (Real.pi/2) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jN : (j:ℝ) < (N/2:ℕ) := by exact_mod_cast hjN
  have decomp : 2*((N/2:ℕ):ℝ)+(N%2:ℕ)=N := by exact_mod_cast (show 2*(N/2)+N%2=N by omega)
  have parity : 0 ≤ ((N%2:ℕ):ℝ) := by positivity
  have pn : 0 < (N:ℝ)+1/2 := by positivity
  constructor
  · exact div_pos (mul_pos Real.pi_pos (by linarith)) pn
  · apply (div_lt_iff₀ pn).mpr
    have ineq : ((N/2:ℕ):ℝ)-j+(N%2:ℕ)/2 < ((N:ℝ)+1/2)/2 := by linarith
    linarith [mul_lt_mul_of_pos_left ineq Real.pi_pos]

private theorem target_succ (N j : ℕ) : saddleTarget N (j+1) < saddleTarget N j := by
  apply div_lt_div_of_pos_right _ (show 0 < (N:ℝ)+1/2 by positivity)
  apply mul_lt_mul_of_pos_left _ Real.pi_pos
  push_cast
  linarith

noncomputable def testAngle (N : ℕ) (A s : ℝ) (u : ℕ → ℝ) (j : ℕ) :=
  if j ≤ 4 then airyAngle A s (N+1) (u j) else saddleAngle A s (saddleTarget N j)

private theorem angle_mem {N j : ℕ} (hj : 0 < j) (hjN : j < N/2) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    {u : ℕ → ℝ} (hu : ∀ j, 0 < j → j ≤ 4 → 0 < u j) :
    testAngle N A s u j ∈ Ioo (0:ℝ) (Real.pi/2) := by
  unfold testAngle
  split
  · exact (airyAngle_spec hA hs (by positivity) (hu j hj (by assumption))).1
  · exact (saddleAngle_spec hA hs (saddleTarget_mem hj hjN)).1

private theorem angle_succ {N j : ℕ} (hj : 0 < j) (hjN : j+1 < N/2) {A s : ℝ} (hA : 0 < A) (hs : 0 ≤ s)
    {u : ℕ → ℝ} (hu : ∀ j, 0 < j → j ≤ 4 → 0 < u j)
    (inc : ∀ j, 0 < j → j < 4 → u j < u (j+1))
    (gap : ((N:ℝ)+1/2)*(Real.pi/2-phase A s (airyAngle A s (N+1) (u 4))) ≤ 13549/1000) :
    testAngle N A s u j < testAngle N A s u (j+1) := by
  have mn : 0 < (N:ℝ)+1 := by positivity
  by_cases h : j+1 ≤ 4
  · simp only [testAngle,h,show j ≤ 4 by omega,↓reduceIte]
    exact airyAngle_increases hA hs mn (hu _ hj (by omega)) (hu _ (by omega) h) (inc _ hj (by omega))
  by_cases h' : j ≤ 4
  · obtain rfl : j=4 := by omega
    simp only [testAngle,show 4 ≤ 4 by decide,show ¬ 4+1 ≤ 4 by decide,↓reduceIte]
    obtain ⟨b₁,_⟩ := airyAngle_spec hA hs mn (hu 4 (by decide) (by decide))
    obtain ⟨b₂,eq⟩ := saddleAngle_spec hA hs (saddleTarget_mem (by decide : 1 ≤ 4+1) hjN)
    apply ((phase_decreases hA hs).lt_iff_gt b₂ b₁).mp
    rw [eq]
    unfold saddleTarget
    apply (div_lt_iff₀ (show 0 < (N:ℝ)+1/2 by positivity)).mpr
    have dc : ((N:ℝ)+1/2)/2-(((N/2:ℕ):ℝ)-(4+1)+(N%2:ℕ)/2) = 21/4 := by
      have H : 2*((N/2:ℕ):ℝ)+(N%2:ℕ)=N := by exact_mod_cast (show 2*(N/2)+N%2=N by omega)
      linarith
    push_cast
    nlinarith [Real.pi_gt_three,congrArg (fun t : ℝ => Real.pi*t) dc]
  · simp only [testAngle,h,h',↓reduceIte]
    obtain ⟨b₁,e₁⟩ := saddleAngle_spec hA hs (saddleTarget_mem hj (by omega : j < N/2))
    obtain ⟨b₂,e₂⟩ := saddleAngle_spec hA hs (saddleTarget_mem (by omega : 1 ≤ j+1) hjN)
    apply ((phase_decreases hA hs).lt_iff_gt b₂ b₁).mp
    rw [e₁,e₂]
    exact target_succ N j

private theorem at_infinity {N : ℕ} (hn : 2 ≤ N) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∃ y, x < y ∧ 0 < (-1:ℝ)^(N/2)*(pencil N c).eval y := by
  let q := C ((-1:ℝ)^(N/2))*pencil N c
  have ne : (-1:ℝ)^(N/2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have D : 0 < q.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [show q.natDegree = _ from natDegree_C_mul ne,pencil_degree _ (by omega) _ hc.ne']
    omega
  have lead : 0 ≤ q.leadingCoeff := by
    have mass : 0 ≤ ((reduced (N/2) (N-2*(N/2))).leadingCoeff:ℝ) := by
      exact_mod_cast (reduced_shape (N/2) (N-2*(N/2)) (by omega)).nonneg _
    have e : (-1:ℝ)^(N/2)*(-c)^(N/2)=c^(N/2) := by rw [← mul_pow]; norm_num
    rw [show q.leadingCoeff = _ from leadingCoeff_mul _ _,leadingCoeff_C,pencil_leadingCoeff _ (by omega) _ hc.ne',
      mul_left_comm,e]
    exact mul_nonneg mass (pow_nonneg hc.le _)
  obtain ⟨y,hy,hp⟩ := ((Filter.eventually_gt_atTop x).and
    ((q.tendsto_atTop_of_leadingCoeff_nonneg D lead).eventually_gt_atTop 0)).exists
  exact ⟨y,hy,by simpa [q] using hp⟩

/-- Four increasing positive Airy levels (specified as cubes), their sign
bounds and the integer-phase sign bounds imply the full right-hand count.
The interfacial upper bound is the outward-rounded value in the manuscript. -/
theorem positive_roots_of_probe_signs {N : ℕ} (hN : 364 ≤ N) {c : ℝ} (hc : 0 < c)
    (u : ℕ → ℝ) (hu : ∀ j, 0 < j → j ≤ 4 → 0 < u j)
    (inc : ∀ j, 0 < j → j < 4 → u j < u (j+1))
    (gap : let s := sigma c; let A := turnIntegral s
      ((N:ℝ)+1/2)*(Real.pi/2-phase A s (airyAngle A s (N+1) (u 4))) ≤ 13549/1000)
    (airy : let s := sigma c; let A := turnIntegral s
      ∀ j, 0 < j → j ≤ 4 → 0 < (-1:ℝ)^j*(pencil N c).eval (physical c (airyAngle A s (N+1) (u j))))
    (saddle : let s := sigma c; let A := turnIntegral s
      ∀ j, 5 ≤ j → j < N/2 → 0 < (-1:ℝ)^j*(pencil N c).eval (physical c (saddleAngle A s (saddleTarget N j)))) :
    ∃ root : Fin (N/2) → ℝ, Function.Injective root ∧
      ∀ j, turn c < root j ∧ (pencil N c).eval (root j) = 0 := by
  let s := sigma c
  let A := turnIntegral s
  let d := N/2
  have hd : 6 ≤ d := by dsimp [d]; omega
  have sp : 0 ≤ s := (sigma_mem hc).1.le
  have Ap : 0 < A := turnIntegral_pos (sigma_mem hc)
  let a := testAngle N A s u
  let t (j : ℕ) := physical c (a j)
  have mem (j : ℕ) (hj : 0 < j) (hj' : j < d) := angle_mem hj hj' Ap sp hu
  have t0 (j : ℕ) (hj : 0 < j) (hj' : j < d) : turn c < t j := by
    have m := mem j hj hj'
    simpa only [physical,Real.cos_zero,one_pow,div_one,t] using
      physical_increases hc (show (0:ℝ) ∈ Ico 0 (Real.pi/2) from ⟨le_rfl,Real.pi_div_two_pos⟩)
        ⟨m.1.le,m.2⟩ m.1
  have step (j : ℕ) (hj : 0 < j) (hj' : j+1 < d) : t j < t (j+1) := by
    have m := mem j hj (by omega)
    have n := mem (j+1) (by omega) hj'
    exact physical_increases hc ⟨m.1.le,m.2⟩ ⟨n.1.le,n.2⟩ (angle_succ hj hj' Ap sp hu inc gap)
  have signs (j : ℕ) (hj : 0 < j) (hj' : j < d) : 0 < (-1:ℝ)^j*(pencil N c).eval (t j) := by
    by_cases h : j ≤ 4
    · simpa only [t,a,testAngle,h,↓reduceIte,A,s] using airy j hj h
    · simpa only [t,a,testAngle,h,↓reduceIte,A,s] using saddle j (by omega) hj'
  obtain ⟨far,hfar,sgn⟩ := at_infinity (by omega : 2 ≤ N) hc (t (d-1))
  let point (j : ℕ) := if j=0 then turn c else if j=d then far else t j
  have first : point 0 = turn c := by simp [point]
  have last : point d = far := by simp [point,show d ≠ 0 by omega]
  have mid (j) (h : 0 < j) (h' : j < d) : point j = t j := by simp [point,h.ne',h'.ne]
  have increasing (j) (hj : j < d) : point j < point (j+1) := by
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · rw [first,mid 1 (by decide) (by omega)]
      exact t0 1 (by decide) (by omega)
    rcases lt_or_eq_of_le (show j+1 ≤ d by omega) with h | h
    · rw [mid _ hp hj,mid _ (by omega) h]
      exact step j hp h
    · rw [mid _ hp hj,h,last,show j=d-1 by omega]
      exact hfar
  have sign (j) (hj : j ≤ d) : 0 < (-1:ℝ)^j*(pencil N c).eval (point j) := by
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · rw [first,pow_zero,one_mul]
      exact pencil_pos_through_turn (by omega) hc (by unfold turn; positivity) le_rfl
    rcases lt_or_eq_of_le hj with h | rfl
    · rw [mid _ hp h]; exact signs _ hp h
    · rw [last]; exact sgn
  let pts (j : Fin (d+1)) := point j.val
  have br (j : Fin d) : pts j.castSucc < pts j.succ ∧
      (pencil N c).eval (pts j.castSucc)*(pencil N c).eval (pts j.succ) < 0 := by
    refine ⟨increasing _ j.isLt,?_⟩
    have H := mul_pos (sign j.val j.isLt.le) (sign (j.val+1) j.isLt)
    rw [mul_mul_mul_comm,← pow_add] at H
    have odd : Odd (j.val+(j.val+1)) := ⟨j.val,by omega⟩
    rwa [odd.neg_one_pow,neg_one_mul,neg_pos] at H
  obtain ⟨r,hr,inside⟩ := roots_in_brackets pts br
  have ordered : StrictMono pts := Fin.strictMono_iff_lt_succ.mpr (fun j => (br j).1)
  refine ⟨r,hr.injective,fun j => ⟨?_,(inside j).2⟩⟩
  exact (show turn c = pts 0 from first.symm) ▸
    (ordered.monotone (Fin.zero_le j.castSucc)).trans_lt (inside j).1.1

end GLZ.PositivePhase
