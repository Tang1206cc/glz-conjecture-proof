module

public import GLZ.FirstProbeMass
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! At the first negative-axis probes the whole central row has one sign.
The two sides of that row have less total mass than its first term. -/

@[expose] public section

namespace GLZ.FirstProbe

open Finset Real WaveNodes

private noncomputable def gap (q : ℝ) (J i : ℕ) : ℝ :=
  if i = J then 0 else q^(if i < J then J-i else i-J)

private theorem gap_hasSum {q : ℝ} (hq : 0 ≤ q) (h1 : q < 1) (J : ℕ) :
    ∃ b : ℝ, HasSum (gap q J) b ∧ b ≤ 2*q/(1-q) := by
  let f (i : ℕ) := if i < J then q^(J-i) else 0
  let g (i : ℕ) := if J < i then q^(i-J) else 0
  have geom := hasSum_geometric_of_lt_one hq h1
  have geom' : HasSum (fun i : ℕ => q^(i+1)) (q/(1-q)) := by
    simpa only [pow_succ', div_eq_mul_inv] using geom.mul_left q
  have hf : HasSum f (∑ i ∈ range J, f i) :=
    hasSum_sum_of_ne_finset_zero (fun i hi => by simp [f, show ¬i < J from mt mem_range.mpr hi])
  have hg : HasSum g (q/(1-q)) := by
    have hz : ∑ i ∈ range (J+1), g i = 0 := sum_eq_zero fun i hi => by
      have h := mem_range.mp hi
      simp [g, show ¬J < i by omega]
    rw [← add_zero (q/(1-q)),← hz,← hasSum_nat_add_iff]
    apply geom'.congr_fun
    intro i
    simp [g, show J < i+(J+1) by omega, show i+(J+1)-J = i+1 by omega]
  have left : (∑ i ∈ range J, f i) ≤ q/(1-q) := by
    have reflected := sum_range_reflect (fun i : ℕ => q^(i+1)) J
    have eq : (∑ i ∈ range J, f i) = ∑ i ∈ range J, q^(J-1-i+1) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp [f, h, show J-1-i+1 = J-i by omega]
    rw [eq, reflected, ← geom'.tsum_eq]
    exact geom'.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq _)
  refine ⟨(∑ i ∈ range J, f i)+q/(1-q), (hf.add hg).congr_fun ?_, ?_⟩
  · intro i
    rcases lt_trichotomy i J with h | rfl | h
    · simp [gap, f, g, h, h.ne, not_lt_of_ge h.le]
    · simp [gap, f, g]
    · simp [gap, f, g, h, h.ne', not_lt_of_ge h.le]
  · linarith [show 2*q/(1-q)=2*(q/(1-q)) by ring]

private theorem central_dominates {N J : ℕ} (hN : 400 ≤ N) (hJ : 4*(J+1)^2 ≤ N)
    {a : ℝ} (ha : 1 < a) :
    let r := NegativeClock.small N a (J+1)
    let v := a/(a-1)
    0 < (-1:ℝ)^(J+1) *
      ∑' ij : ℕ × ℕ, (term N a v r ij.1 ij.2 + term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2) := by
  let r := NegativeClock.small N a (J+1)
  let v := a/(a-1)
  let D := nodeWeight N a r J * centralFactor N a J
  let F (ij : ℕ × ℕ) := term N a v r ij.1 ij.2 + term N a⁻¹ (-(1/(a-1))) r ij.1 ij.2
  let row (i : ℕ) := ∑' k : ℕ, mass N a r i k
  let signed (i : ℕ) := (-1:ℝ)^(i+1)*row i
  let tail (i : ℕ) := if i = J then 0 else signed i
  let q : ℝ := 23/100
  have hn : 0 < N := by omega
  have ap : 0 < a := by linarith
  have vp : 0 < v := by dsimp [v]; positivity
  obtain ⟨rp,rj,rH,rsmall⟩ := radius_bounds hN (Nat.succ_pos J) hJ ha.le
  change 0 < r at rp
  have rj' : ((J:ℝ)+1)*r ≤ 1/10000 := by simpa only [Nat.cast_add_one] using rj.le
  have rH' : 40 ≤ (N:ℝ)/((J:ℝ)+1) := by simpa only [Nat.cast_add_one] using rH
  have cf := centralFactor_pos ha hn J
  have Dp : 0 < D := by unfold D nodeWeight; positivity [beta_pos ap J]
  have Fsum : Summable F :=
    (term_summable ap rp.le rsmall N v).add
      (term_summable (inv_pos.mpr ap) rp.le rsmall N (-(1/(a-1))))
  have factor (i k : ℕ) : F (i,k) = v^N * ((-1:ℝ)^(i+1)*mass N a r i k) := by
    have ev : -(1/(a-1)) = -(v*a⁻¹) := by
      dsimp [v]; field_simp
    change term N a v r i k + term N a⁻¹ (-(1/(a-1))) r i k = _
    rw [ev,paired_term a v r N i k,mass,mul_pow]
    ring
  have norm_factor (ij : ℕ × ℕ) : ‖F ij‖ = v^N * mass N a r ij.1 ij.2 := by
    obtain ⟨i,k⟩ := ij
    rw [factor,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos vp _),abs_mul,abs_neg_one_pow,
      one_mul,abs_of_pos (mass_pos hn ha rp i k)]
  have massSum : Summable (fun ij : ℕ × ℕ => mass N a r ij.1 ij.2) := by
    apply (Fsum.norm.mul_left (v^N)⁻¹).congr
    intro ij
    rw [norm_factor,← mul_assoc,inv_mul_cancel₀ (pow_pos vp _).ne',one_mul]
  have rowSum : Summable row := massSum.prod
  have rowNonneg (i : ℕ) : 0 ≤ row i :=
    tsum_nonneg (fun k => (mass_pos hn ha rp i k).le)
  have central : D ≤ row J :=
    (central_mass ha rp N J).trans ((massSum.prod_factor J).le_tsum 0
      (fun k _ => (mass_pos hn ha rp J k).le))
  have signedSum : Summable signed := rowSum.of_norm_bounded fun i => by
    dsimp only [signed]
    rw [Real.norm_eq_abs,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg (rowNonneg i)]
  have outer (i : ℕ) (hi : i ≠ J) : row i ≤ (77/50)*(16/15)*D*gap q J i := by
    have env0 : 0 ≤ envelope N ((J:ℝ)+1) ((i:ℝ)+1) r := by
      have m0 : 0 ≤ max ((J:ℝ)+1) ((i:ℝ)+1) := (by positivity : (0:ℝ) ≤ (J:ℝ)+1).trans
        (le_max_left _ _)
      unfold envelope
      positivity
    have ph := profile_bound hN (Nat.succ_pos J) (Nat.succ_pos i) hJ
      (show i+1 ≠ J+1 by omega) rp.le rj.le rH
    simp only [Nat.cast_add_one, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub] at ph
    have rel := nodeWeight_relative ha.le N i J
    let s := sqrt (((J:ℝ)+1)/((i:ℝ)+1))*exp (-(N:ℝ)*phi (((i:ℝ)+1)/((J:ℝ)+1)))
    let w := envelope N ((J:ℝ)+1) ((i:ℝ)+1) r
    change nodeWeight N a r i ≤ (77/50)*nodeWeight N a r J*s at rel
    rw [gap,ite_eq_right hi]
    calc
      row i ≤ nodeWeight N a r i*centralFactor N a J*w := row_le ha rp hn i J
      _ ≤ ((77/50)*nodeWeight N a r J*s)*(centralFactor N a J*w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right rel (mul_nonneg cf.le env0)
      _ = (77/50)*D*(s*w) := by dsimp [D]; ring
      _ ≤ (77/50)*D*((16/15)*q^(if i<J then J-i else i-J)) :=
        mul_le_mul_of_nonneg_left ph (by positivity)
      _ = _ := by ring
  obtain ⟨b, hb, hb'⟩ := gap_hasSum (show 0 ≤ q by norm_num [q]) (show q < 1 by norm_num [q]) J
  have err : |∑' i, tail i| < D := by
    have ht := tsum_of_norm_bounded (hb.mul_left ((77/50)*(16/15)*D)) (f := tail) (fun i => by
      by_cases h : i = J
      · simp [tail,gap,h]
      · dsimp only [tail, signed]
        rw [ite_eq_right h,Real.norm_eq_abs,abs_mul,abs_neg_one_pow,one_mul,
          abs_of_nonneg (rowNonneg i)]
        exact outer i h)
    rw [Real.norm_eq_abs] at ht
    have hbnd := mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ (77/50:ℝ)*(16/15)*D by positivity)
    dsimp [q] at hbnd
    exact ht.trans_lt (hbnd.trans_lt (by nlinarith only [Dp]))
  have S : 0 < (-1:ℝ)^(J+1)*(∑' i, signed i) := by
    have sq : (-1:ℝ)^(J+1)*(-1:ℝ)^(J+1) = 1 := by rw [← mul_pow]; norm_num
    have herr : -D < (-1:ℝ)^(J+1)*(∑' i, tail i) := by
      have h : |(-1:ℝ)^(J+1)*(∑' i, tail i)| < D := by rwa [abs_mul,abs_neg_one_pow,one_mul]
      exact (abs_lt.mp h).1
    rw [signedSum.tsum_eq_add_tsum_ite J]
    change 0 < (-1:ℝ)^(J+1)*(signed J+(∑' i, tail i))
    dsimp only [signed]
    rw [mul_add,← mul_assoc,sq,one_mul]
    linarith
  have reindex : (∑' ij, F ij) = v^N * (∑' i, signed i) := by
    rw [Fsum.tsum_prod,← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [signed, row]
    rw [← tsum_mul_left,← tsum_mul_left]
    exact tsum_congr (factor i)
  change 0 < (-1:ℝ)^(J+1)*(∑' ij, F ij)
  rw [reindex, mul_left_comm]
  exact mul_pos (pow_pos vp _) S

/-- Strict signs at all probes in the initial range, uniformly in the
positive spectral parameter represented by `a / (a - 1)^2`. -/
theorem small_probe_sign {N j : ℕ} (hN : 400 ≤ N) (hj : 1 ≤ j) (hquad : 4*j^2 ≤ N)
    {a : ℝ} (ha : 1 < a) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(NegativeClock.small N a j)) := by
  obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  let r := NegativeClock.small N a (J+1)
  obtain ⟨rp,_,_,rs⟩ := radius_bounds hN hj hquad ha.le
  have e := pencil_two_waves ha rp.le rs (show 0 < N by omega)
  have s := central_dominates hN hquad ha
  have p := mul_pos (pow_pos (show 0 < 1+r by linarith) (2*N+1)) s
  change 0 < (1+r)^(2*N+1)*((-1:ℝ)^(J+1)*_) at p
  rw [mul_left_comm,e] at p
  rw [pow_succ]
  exact pos_of_mul_pos_left (by convert p using 1; ring) rp.le

theorem first_probe_sign {N j : ℕ} (hN : 400 ≤ N) (hj : 1 ≤ j)
    (hcut : j ≤ NegativeClock.cut N) {a : ℝ} (ha : 1 < a) :
    0 < (-1:ℝ)^(j+1)*(pencil N (a/(a-1)^2)).eval (-(NegativeClock.probe N a ha j)) := by
  have hs : j*j ≤ NegativeClock.cut N*NegativeClock.cut N := Nat.mul_self_le_mul_self hcut
  have hb := (NegativeClock.cut_bounds hN).2
  rw [NegativeClock.probe, ite_eq_left hcut]
  apply small_probe_sign hN hj _ ha
  simp only [pow_two] at hb ⊢
  omega

/-- The initial probes certify floor(sqrt(N)/2)-1 distinct negative roots
for every positive spectral parameter at N ≥ 400. -/
theorem pencil_has_initial_negative_roots {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c) :
    ∃ root : Fin (NegativeClock.cut N-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0 := by
  obtain ⟨a, ⟨ha, rfl⟩, _⟩ := NegativeClock.parameter hc
  let L := NegativeClock.cut N
  let p := pencil N (a/(a-1)^2)
  let q := p.comp (-Polynomial.X)
  let points (j : Fin (L-1+1)) := NegativeClock.probe N a ha (j.val+1)
  have hL : L ≤ N := by
    have h := (NegativeClock.cut_bounds hN).2
    have hp := (NegativeClock.cut_bounds hN).1
    change 4*L^2 ≤ N at h
    change 10 ≤ L at hp
    nlinarith
  have brackets (j : Fin (L-1)) : points j.castSucc < points j.succ ∧
      q.eval (points j.castSucc)*q.eval (points j.succ) < 0 := by
    have hj := j.isLt
    refine ⟨NegativeClock.probe_succ (j := j.val+1) hN (by omega) (by omega) ha, ?_⟩
    have s := first_probe_sign (j := j.val+1) hN (by omega) (by change j.val+1 ≤ L; omega) ha
    have t := first_probe_sign (j := j.val+2) hN (by omega) (by change j.val+2 ≤ L; omega) ha
    have hprod := mul_pos s t
    have hpar : (-1:ℝ)^(j.val+1+1)*(-1:ℝ)^(j.val+2+1) = -1 := by
      rw [← pow_add]
      exact (show Odd (j.val+1+1+(j.val+2+1)) from ⟨j.val+2,by omega⟩).neg_one_pow
    rw [mul_mul_mul_comm,hpar,neg_one_mul,neg_pos] at hprod
    simpa only [p,q,points,Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
      Fin.val_castSucc,Fin.val_succ] using hprod
  obtain ⟨r, hr, he⟩ := roots_in_brackets points brackets
  refine ⟨fun j => -r j, fun i j hij => hr.injective (neg_injective hij), ?_⟩
  intro j
  refine ⟨neg_lt_zero.mpr ((NegativeClock.probe_pos N (j.val+1) ha).trans (he j).1.1), ?_⟩
  simpa [q, p] using (he j).2

end GLZ.FirstProbe
