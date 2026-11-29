module

public import GLZ.Mobius

/-! For c > 0 the entire positive interval from 1 through the turning
point 1 + 1/(4c) is zero-free. The proof uses coefficient positivity after
translating the Möbius coordinate and changing the basis of the pair. -/

@[expose] public section

namespace GLZ

open Polynomial

private def CoeffNonneg (p : ℝ[X]) : Prop := ∀ j, 0 ≤ p.coeff j

private theorem CoeffNonneg.add {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p+q) := fun j => by rw [coeff_add]; exact add_nonneg (hp _) (hq _)

private theorem CoeffNonneg.mul {p q : ℝ[X]} (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p*q) := fun j => by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

private theorem CoeffNonneg.deriv {p : ℝ[X]} (hp : CoeffNonneg p) : CoeffNonneg p.derivative :=
  fun j => by rw [coeff_derivative]; exact mul_nonneg (hp _) (by positivity)

private theorem xNonneg : CoeffNonneg X := fun j => by rw [coeff_X]; split <;> norm_num

private structure PositiveStart (p : ℝ[X]) : Prop where
  nonnegative : CoeffNonneg p
  constant : 0 < p.coeff 0
  linear : 0 < p.coeff 1

private theorem PositiveStart.mul {p q : ℝ[X]} (hp : PositiveStart p) (hq : CoeffNonneg q)
    (h0 : 0 < q.coeff 0) : PositiveStart (p*q) := by
  refine ⟨hp.nonnegative.mul hq, by simpa using mul_pos hp.constant h0, ?_⟩
  rw [mul_coeff_one]
  nlinarith [mul_pos hp.linear h0, mul_nonneg hp.constant.le (hq 1)]

private theorem PositiveStart.eval {p : ℝ[X]} (hp : PositiveStart p) {x : ℝ} (hx : 0 ≤ x) :
    0 < p.eval x := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (hp.nonnegative j) (pow_nonneg hx j)
  · exact ⟨0, by simp, by simpa using hp.constant⟩

private noncomputable def edgeZ (c : ℝ) : ℝ[X] := X + C (4*c)

private theorem linearStart {b : ℝ} (hb : 0 < b) : PositiveStart (X+C b) := by
  refine ⟨?_, by simpa using hb, by simp⟩
  apply xNonneg.add
  intro j
  simp only [coeff_C]
  split <;> positivity

private noncomputable def reflected (c : ℝ) (p : ℝ[X]) : ℝ[X] := -p.comp (-edgeZ c)

private theorem reflected_deriv (c : ℝ) (p : ℝ[X]) :
    (reflected c p).derivative = p.derivative.comp (-edgeZ c) := by
  simp [reflected,edgeZ,derivative_comp]

private theorem edge_recurrences (c : ℝ) (p q : ℝ[X]) :
    2 * reflected c (X*mobiusEuler q) =
      edgeZ c * (edgeZ c * (edgeZ c+1)) *
        ((reflected c p).derivative + (2*reflected c q-reflected c p).derivative) ∧
    2 * (2*reflected c (X*mobiusEuler q + C c*mobiusEuler p) -
          reflected c (X*mobiusEuler q)) =
      edgeZ c * (edgeZ c+1) * (X*(reflected c p).derivative +
        edgeZ c*(2*reflected c q-reflected c p).derivative) := by
  constructor <;>
    simp [reflected, edgeZ, mobiusEuler, derivative_comp, mul_comp, add_comp, sub_comp,
      map_mul, show (C (4:ℝ) : ℝ[X]) = 4 from map_ofNat C 4] <;> ring

private theorem edge_pair (c : ℝ) (hc : 0 < c) (n : ℕ) :
    PositiveStart (reflected c (mobiusPair c n).1) ∧
    CoeffNonneg (2 * reflected c (mobiusPair c n).2 - reflected c (mobiusPair c n).1) := by
  have hZ : PositiveStart (edgeZ c) := linearStart (by positivity : 0 < 4*c)
  have hZ1 : PositiveStart (edgeZ c+1) := by
    rw [show edgeZ c+1 = X+C (4*c+1) by simp [edgeZ]; ring]
    exact linearStart (by positivity)
  have hV := hZ.mul hZ1.nonnegative hZ1.constant
  induction n with
  | zero =>
    simp only [mobiusPair,reflected,X_comp, neg_neg]
    exact ⟨hZ, by simpa only [two_mul, add_sub_cancel_left] using hZ.nonnegative⟩
  | succ n ih =>
    let p := (mobiusPair c n).1
    let q := (mobiusPair c n).2
    let F := reflected c p
    let H := 2*reflected c q - F
    have fp : PositiveStart F := ih.1
    have hp : CoeffNonneg H := ih.2
    have sum := fp.nonnegative.deriv.add hp.deriv
    have root : 0 < (F.derivative + H.derivative).coeff 0 := by
      rw [coeff_add]
      have hf : 0 < F.derivative.coeff 0 := by simpa [coeff_derivative] using fp.linear
      linarith [hp.deriv 0]
    have fhalf := (hZ.mul hV.nonnegative hV.constant).mul sum root
    have hhalf := hV.nonnegative.mul ((xNonneg.mul fp.nonnegative.deriv).add (hZ.nonnegative.mul hp.deriv))
    obtain ⟨fEq,hEq⟩ := edge_recurrences c p q
    change PositiveStart (reflected c (X*mobiusEuler q)) ∧
      CoeffNonneg (2*reflected c (X*mobiusEuler q+C c*mobiusEuler p)-reflected c (X*mobiusEuler q))
    have fc (j : ℕ) := congrArg (fun r : ℝ[X] => r.coeff j) fEq
    have hhc (j : ℕ) := congrArg (fun r : ℝ[X] => r.coeff j) hEq
    simp only [coeff_ofNat_mul] at fc hhc
    refine ⟨⟨fun j => ?_, ?_, ?_⟩, fun j => ?_⟩
    · linarith [fc j, fhalf.nonnegative j]
    · linarith [fc 0, fhalf.constant]
    · linarith [fc 1, fhalf.linear]
    · linarith [hhc j, hhalf j]

/-- Strict positivity up to and including the turning point of the manuscript. -/
theorem pencil_pos_to_turn {n : ℕ} (hn : 0 < n) {c x : ℝ} (hc : 0 < c) (hx : 1 < x)
    (hend : x ≤ 1+1/(4*c)) : 0 < (pencil n c).eval x := by
  let s := (1-x)⁻¹
  let t := -s - 4*c
  have hden : 0 < x-1 := sub_pos.mpr hx
  have h4 : 0 < 4*c := by positivity
  have hinv : 4*c ≤ (x-1)⁻¹ := by
    rw [le_inv_comm₀ h4 hden]
    linarith [show (4*c)⁻¹ = 1/(4*c) by ring]
  have ht : 0 ≤ t := by
    have se : s = -(x-1)⁻¹ := by dsimp [s]; rw [← inv_neg, neg_sub]
    change 0 ≤ -s - 4*c
    rw [se, neg_neg]
    linarith
  have hF := (edge_pair c hc n).1.eval ht
  have eqs : -(t+4*c) = s := by dsimp [t]; ring
  simp only [reflected,eval_neg,eval_comp,edgeZ,eval_add,eval_X,eval_C,eqs] at hF
  have hs : (1-x)*s = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hx.ne)
  have eq := mobiusPair_eval hn c x s hs
  change x * (pencil n c).eval x = (1-x)^(2*n+1) * (mobiusPair c n).1.eval s at eq
  have hpow : (1-x)^(2*n+1) < 0 := by
    rw [pow_succ, pow_mul]
    exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne)) n) (by linarith)
  have hp : 0 < x * (pencil n c).eval x := eq ▸ mul_pos_of_neg_of_neg hpow (by linarith)
  exact (mul_pos_iff.mp hp).resolve_right (fun h => (by linarith : ¬ x < 0) h.1) |>.2

end GLZ
