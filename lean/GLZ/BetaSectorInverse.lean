module

public import GLZ.BetaSectorGeometry
public import GLZ.CompactInverseFiber
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Each half of the Beta disk contains exactly one inverse point.
The inverse is analytic throughout the enlarged time sector. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter Metric
open scoped Topology

private def betaHalfDisk (g : ℝ) (right : Bool) : Set ℂ :=
  {z | ‖z‖ ≤ 2 ∧ if right then betaStationary g ≤ z.re else z.re ≤ betaStationary g}

private def betaOpenHalfDisk (g : ℝ) (right : Bool) : Set ℂ :=
  {z | ‖z‖ < 2 ∧ if right then betaStationary g < z.re else z.re < betaStationary g}

private theorem betaHalfDisk_compact (g : ℝ) (right : Bool) : IsCompact (betaHalfDisk g right) := by
  cases right
  · have e : betaHalfDisk g false = Metric.closedBall 0 2 ∩ re ⁻¹' Iic (betaStationary g) := by
      ext z
      simp [betaHalfDisk,Metric.mem_closedBall,dist_zero_right]
    rw [e]
    exact (isCompact_closedBall _ _).inter_right (isClosed_Iic.preimage continuous_re)
  · have e : betaHalfDisk g true = Metric.closedBall 0 2 ∩ re ⁻¹' Ici (betaStationary g) := by
      ext z
      simp [betaHalfDisk,Metric.mem_closedBall,dist_zero_right]
    rw [e]
    exact (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_re)

private theorem betaOpenHalfDisk_open (g : ℝ) (right : Bool) : IsOpen (betaOpenHalfDisk g right) := by
  cases right
  · exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_re continuous_const)
  · exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const continuous_re)

private theorem betaOpenHalfDisk_subset (g : ℝ) (right : Bool) :
    betaOpenHalfDisk g right ⊆ betaHalfDisk g right := by
  intro z hz
  obtain ⟨a,b⟩ := hz
  refine ⟨a.le,?_⟩
  cases right <;> exact b.le

private theorem betaStationary_Ioo (g : ℝ) : betaStationary g ∈ Ioo (-1:ℝ) 1 := by
  have C := (betaStationary_spec g).1
  have h : |betaStationary g| < 1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow]
    linarith only [C]
  exact abs_lt.mp h

private theorem betaSectorFun_zero_iff (g : ℝ) (z : ℂ) :
    betaSectorFun g z = 0 ↔ z = 1 ∨ z = -1 := by
  rw [betaSectorFun,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]
  constructor
  · intro h
    have E : (z-1)*(z+1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp E with H | H
    · exact Or.inl (sub_eq_zero.mp H)
    · right
      linear_combination H
  · rintro (rfl | rfl) <;> norm_num

private theorem betaHalfDisk_zero {g : ℝ} (right : Bool) :
    ∃! z : ℂ, z ∈ betaHalfDisk g right ∧ betaSectorFun g z = 0 := by
  have a := betaStationary_Ioo g
  cases right
  · refine ⟨-1,⟨?_,(betaSectorFun_zero_iff _ _).mpr (Or.inr rfl)⟩,?_⟩
    · exact ⟨by norm_num,by change (-1:ℝ) ≤ betaStationary g; exact a.1.le⟩
    · intro w hw
      rcases (betaSectorFun_zero_iff _ _).mp hw.2 with h | h
      · have R := hw.1.2
        change w.re ≤ betaStationary g at R
        rw [h,one_re] at R
        exact (not_le_of_gt a.2 R).elim
      · exact h
  · refine ⟨1,⟨?_,(betaSectorFun_zero_iff _ _).mpr (Or.inl rfl)⟩,?_⟩
    · exact ⟨by norm_num,by change betaStationary g ≤ (1:ℝ); exact a.2.le⟩
    · intro w hw
      rcases (betaSectorFun_zero_iff _ _).mp hw.2 with h | h
      · exact h
      · have R := hw.1.2
        change betaStationary g ≤ w.re at R
        rw [h,neg_re,one_re] at R
        exact (not_le_of_gt a.1 R).elim

private theorem betaHalfDisk_regular_fiber {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {t z : ℂ} (ht : t ∈ betaTimeSector) (right : Bool) (hz : z ∈ betaHalfDisk g right)
    (he : betaSectorFun g z = betaSectorTarget g t) : z ∈ betaOpenHalfDisk g right := by
  have b : ‖z‖ < 2 := lt_of_le_of_ne hz.1 (fun e => betaSectorFun_ne_target_boundary hg ht e he)
  have c : z.re ≠ betaStationary g := fun e => betaSectorTarget_ne_vertical ht e he
  refine ⟨b,?_⟩
  cases right
  · exact lt_of_le_of_ne (show z.re ≤ betaStationary g from hz.2) c
  · exact lt_of_le_of_ne (show betaStationary g ≤ z.re from hz.2) c.symm

private theorem betaHalfDisk_unique {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1)
    {t : ℂ} (ht : t ∈ betaTimeSector) (right : Bool) :
    ∃! z : ℂ, z ∈ betaHalfDisk g right ∧ betaSectorFun g z = betaSectorTarget g t := by
  let γ (u : ℝ) := (u:ℂ)*betaSectorTarget g t
  have cγ : Continuous γ := continuous_ofReal.mul_const _
  have cF : Continuous (betaSectorFun g) := (show Differentiable ℂ (betaSectorFun g) from
    fun z => (betaSectorFun_deriv g z).differentiableAt).continuous
  have regular (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ betaHalfDisk g right)
      (he : betaSectorFun g z = γ u) : z ∈ interior (betaHalfDisk g right) ∧
        ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt (betaSectorFun g) d z := by
    have zU : z ∈ betaOpenHalfDisk g right := by
      rcases eq_or_lt_of_le hu.1 with rfl | up
      · have he₀ : betaSectorFun g z = 0 := by simpa only [γ,ofReal_zero,zero_mul] using he
        have a := betaStationary_Ioo g
        have Z := (betaSectorFun_zero_iff g z).mp he₀
        have e : z.re ≠ betaStationary g := by
          rcases Z with rfl | rfl
          · rw [one_re]; exact a.2.ne'
          · rw [neg_re,one_re]; exact a.1.ne
        have b : ‖z‖ < 2 := by rcases Z with rfl | rfl <;> norm_num
        refine ⟨b,?_⟩
        cases right
        · exact lt_of_le_of_ne (show z.re ≤ betaStationary g from hz.2) e
        · exact lt_of_le_of_ne (show betaStationary g ≤ z.re from hz.2) e.symm
      · let p := t-(Real.log u:ℂ)
        have L : Real.log u ≤ 0 := Real.log_nonpos up.le hu.2
        have hP : p ∈ betaTimeSector := by
          change 0 < p.re ∧ |p.im| < _
          simp only [p,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
          exact ⟨by linarith only [ht.1,L],by linarith only [ht.2,L]⟩
        have ph : betaSectorTarget g p = γ u := by
          unfold betaSectorTarget p γ
          rw [show (betaPeak g:ℂ)-(t-(Real.log u:ℂ)) =
            (Real.log u:ℂ)+((betaPeak g:ℂ)-t) by ring,Complex.exp_add,← ofReal_exp,Real.exp_log up]
          rfl
        exact betaHalfDisk_regular_fiber hg hP right hz (he.trans ph.symm)
    have H : z ∈ interior (betaHalfDisk g right) :=
      interior_maximal (betaOpenHalfDisk_subset _ _) (betaOpenHalfDisk_open _ _) zU
    have zn : z ≠ (betaStationary g:ℂ) := by
      intro eq
      have e := congrArg re eq
      rw [ofReal_re] at e
      cases right
      · exact (show z.re < betaStationary g from zU.2).ne e
      · exact (show betaStationary g < z.re from zU.2).ne' e
    have a : AnalyticAt ℂ (betaSectorFun g) z := by unfold betaSectorFun; fun_prop
    exact ⟨H,_,betaSectorFun_deriv_ne hg hz.1 zn,a.hasStrictDerivAt⟩
  have start : ∃! z : ℂ, z ∈ betaHalfDisk g right ∧ betaSectorFun g z = γ 0 := by
    simpa only [γ,ofReal_zero,zero_mul] using betaHalfDisk_zero (g := g) right
  simpa only [γ,ofReal_one,one_mul] using
    existsUnique_regular_fiber_along_path (betaHalfDisk_compact _ _) cF.continuousOn cγ regular start 1
      ⟨zero_le_one,le_rfl⟩

@[no_expose] noncomputable def betaSectorInverse (g : ℝ) (right : Bool) (t : ℂ) : ℂ :=
  Classical.epsilon fun z => z ∈ betaHalfDisk g right ∧ betaSectorFun g z = betaSectorTarget g t

theorem betaSectorInverse_spec {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t : ℂ} (ht : t ∈ betaTimeSector)
    (right : Bool) :
    let z := betaSectorInverse g right t
    ‖z‖ < 2 ∧ (if right then betaStationary g < z.re else z.re < betaStationary g) ∧
      betaSectorFun g z = betaSectorTarget g t := by
  unfold betaSectorInverse
  obtain ⟨h,e⟩ := Classical.epsilon_spec (betaHalfDisk_unique hg ht right).exists
  obtain ⟨a,b⟩ := betaHalfDisk_regular_fiber hg ht right h e
  exact ⟨a,b,e⟩

theorem betaSectorInverse_eq_of_solution {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) {t z : ℂ}
    (ht : t ∈ betaTimeSector) (right : Bool)
    (hz : ‖z‖ < 2) (side : if right then betaStationary g < z.re else z.re < betaStationary g)
    (e : betaSectorFun g z = betaSectorTarget g t) :
    betaSectorInverse g right t = z := by
  obtain ⟨a,b,c⟩ := betaSectorInverse_spec hg ht right
  exact (betaHalfDisk_unique hg ht right).unique
    ⟨betaOpenHalfDisk_subset _ _ ⟨a,b⟩,c⟩ ⟨betaOpenHalfDisk_subset _ _ ⟨hz,side⟩,e⟩

theorem betaSectorInverse_analyticOnNhd {g : ℝ} (hg : g ∈ Icc (0:ℝ) 1) (right : Bool) :
    AnalyticOnNhd ℂ (betaSectorInverse g right) betaTimeSector := by
  apply DifferentiableOn.analyticOnNhd _ betaTimeSector_open
  intro t ht
  let f := betaSectorFun g
  let F := betaSectorTarget g
  let z := betaSectorInverse g right t
  have e := betaSectorInverse_spec hg ht right
  have x : z ∈ betaOpenHalfDisk g right ∧ f z = F t := ⟨⟨e.1,e.2.1⟩,e.2.2⟩
  have zn : z ≠ (betaStationary g:ℂ) := by
    intro e
    have h := congrArg re e
    rw [ofReal_re] at h
    cases right
    · exact (show z.re < betaStationary g from x.1.2).ne h
    · exact (show betaStationary g < z.re from x.1.2).ne' h
  have fn : deriv f z ≠ 0 := betaSectorFun_deriv_ne hg x.1.1.le zn
  have a : AnalyticAt ℂ f z := by unfold f betaSectorFun; fun_prop
  have df := a.hasStrictDerivAt
  let inv := df.localInverse f (deriv f z) z fn
  have i : inv (f z) = z := (df.eventually_left_inverse fn).self_of_nhds
  have D : DifferentiableAt ℂ inv (F t) :=
    x.2 ▸ (HasStrictDerivAt.hasDerivAt (df.to_localInverse fn)).differentiableAt
  have H : DifferentiableAt ℂ F t := by unfold F betaSectorTarget; fun_prop
  have c : Tendsto (inv ∘ F) (𝓝 t) (𝓝 z) := by
    have D' := (D.comp t H).continuousAt.tendsto
    change Tendsto (inv ∘ F) (𝓝 t) (𝓝 (inv (F t))) at D'
    rw [← x.2,i] at D'
    exact D'
  have EC : ∀ᶠ p in 𝓝 t, f (inv (F p)) = F p := by
    have E : ∀ᶠ u in 𝓝 (F t), f (inv u) = u := x.2 ▸ df.eventually_right_inverse fn
    exact H.continuousAt.tendsto.eventually E
  have eq : (inv ∘ F) =ᶠ[𝓝 t] betaSectorInverse g right := by
    filter_upwards [betaTimeSector_open.mem_nhds ht,
      c.eventually ((betaOpenHalfDisk_open _ _).mem_nhds x.1),EC] with p hp hIn hpEq
    have E := betaSectorInverse_spec hg hp right
    exact (betaHalfDisk_unique hg hp right).unique
      ⟨betaOpenHalfDisk_subset _ _ hIn,hpEq⟩ ⟨betaOpenHalfDisk_subset _ _ ⟨E.1,E.2.1⟩,E.2.2⟩
  exact ((D.comp t H).congr_of_eventuallyEq eq.symm).differentiableWithinAt

end GLZ.WaveNodes
