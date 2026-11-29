module

public import GLZ.ClippedRows
import Mathlib.Algebra.Divisibility.Basic

/-! The same exact packed evaluation as the single-probe checker, with
common remainders computed for groups of dyadic samples. -/

@[expose] public section

namespace GLZ.ModularNumbers

open GLZ.Dyadic

/-- Order-preserving grouping of the probes for one polynomial. -/
inductive ProbeBatch
  | empty
  | single (sample : Sample)
  | join (left right : ProbeBatch)

def ProbeBatch.samples : ProbeBatch → List Sample
  | .empty => []
  | .single sample => [sample]
  | .join left right => left.samples++right.samples

def pointModulus (w : ℕ) (q : Point) : ℤ :=
  ((1:ℤ) <<< (w+q.exponent)) + q.mantissa

def forwardModulus (w E : ℕ) : ProbeBatch → ℤ
  | .empty => 1
  | .single (.inner q) => if q.exponent ≤ E then pointModulus w q else 1
  | .single (.outer _) => 1
  | .join l r => forwardModulus w E l*forwardModulus w E r

def reverseModulus (w E : ℕ) : ProbeBatch → ℤ
  | .empty => 1
  | .single (.inner _) => 1
  | .single (.outer q) => if q.exponent ≤ E then pointModulus w q else 1
  | .join l r => reverseModulus w E l*reverseModulus w E r

private theorem inner_dvd {w E : ℕ} {q : Point} (hq : q.exponent ≤ E)
    {t : ProbeBatch} (h : Sample.inner q ∈ t.samples) :
    pointModulus w q ∣ forwardModulus w E t := by
  induction t with
  | empty => simp [ProbeBatch.samples] at h
  | single s =>
    have e : Sample.inner q = s := by simpa [ProbeBatch.samples] using h
    subst s
    rw [forwardModulus,ite_eq_left hq]
    exact ⟨1,by simp⟩
  | join l r il ir =>
    rw [ProbeBatch.samples,List.mem_append] at h
    rw [forwardModulus]
    rcases h with hl | hr
    · obtain ⟨c,hc⟩ := il hl
      refine ⟨c*forwardModulus w E r,?_⟩
      rw [hc,Int.mul_assoc]
    · obtain ⟨c,hc⟩ := ir hr
      refine ⟨forwardModulus w E l*c,?_⟩
      rw [hc,Int.mul_left_comm]

private theorem outer_dvd {w E : ℕ} {q : Point} (hq : q.exponent ≤ E)
    {t : ProbeBatch} (h : Sample.outer q ∈ t.samples) :
    pointModulus w q ∣ reverseModulus w E t := by
  induction t with
  | empty => simp [ProbeBatch.samples] at h
  | single s =>
    have e : Sample.outer q = s := by simpa [ProbeBatch.samples] using h
    subst s
    rw [reverseModulus,ite_eq_left hq]
    exact ⟨1,by simp⟩
  | join l r il ir =>
    rw [ProbeBatch.samples,List.mem_append] at h
    rw [reverseModulus]
    rcases h with hl | hr
    · obtain ⟨c,hc⟩ := il hl
      refine ⟨c*reverseModulus w E r,?_⟩
      rw [hc,Int.mul_assoc]
    · obtain ⟨c,hc⟩ := ir hr
      refine ⟨reverseModulus w E l*c,?_⟩
      rw [hc,Int.mul_left_comm]

private theorem rawSign_reduce {w E n : ℕ} {cs : List ℤ} {value M : ℤ} {q : Point}
    (h : q.exponent ≤ E → pointModulus w q ∣ M) :
    rawSign w E n cs (value % M) q = rawSign w E n cs value q := by
  by_cases e : q.exponent ≤ E
  · simp only [rawSign,e,↓reduceIte,residueValue]
    have d := Int.emod_emod_of_dvd value (h e)
    unfold pointModulus at d
    rw [d]
  · simp only [rawSign,e,↓reduceIte]

def checkedSign (w E n : ℕ) (cs rev : List ℤ) (a b : ℤ) (s : Sample) : ℤ :=
  chartSign n (rawSign w E n cs a) (rawSign w E n rev b) s

private theorem checkedSign_reduce {w E n : ℕ} {cs rev : List ℤ} {a b : ℤ}
    {t : ProbeBatch} {s : Sample} (hs : s ∈ t.samples) :
    checkedSign w E n cs rev (a % forwardModulus w E t) (b % reverseModulus w E t) s =
      checkedSign w E n cs rev a b s := by
  cases s with
  | inner q =>
    simp only [checkedSign,chartSign]
    exact rawSign_reduce (fun h => inner_dvd h hs)
  | outer q =>
    simp only [checkedSign,chartSign]
    rw [rawSign_reduce (fun h => outer_dvd h hs)]

def signedBatch (w E n : ℕ) (cs rev : List ℤ) : ℤ → ℤ → ProbeBatch → List (Sample×ℤ)
  | _, _, .empty => []
  | a, b, .single s => [(s,checkedSign w E n cs rev a b s)]
  | a, b, .join l r =>
    signedBatch w E n cs rev (a % forwardModulus w E l) (b % reverseModulus w E l) l ++
      signedBatch w E n cs rev (a % forwardModulus w E r) (b % reverseModulus w E r) r

private theorem signedBatch_eq (w E n : ℕ) (cs rev : List ℤ) (a b : ℤ) (t : ProbeBatch) :
    signedBatch w E n cs rev a b t =
      t.samples.map (fun s => (s,checkedSign w E n cs rev a b s)) := by
  induction t generalizing a b with
  | empty => rfl
  | single s => rfl
  | join l r il ir =>
    simp only [signedBatch,il,ir,ProbeBatch.samples,List.map_append]
    congr 1
    · apply List.map_congr_left
      intro s hs
      exact congrArg (Prod.mk s) (checkedSign_reduce (w := w) (E := E) (t := l) hs)
    · apply List.map_congr_left
      intro s hs
      exact congrArg (Prod.mk s) (checkedSign_reduce (w := w) (E := E) (t := r) hs)

def walkSigned (s : Sample) (v : ℤ) : List (Sample×ℤ) → Bool
  | [] => true
  | (t,u)::ts =>
    t.valid && decide (s.num*t.den < t.num*s.den) && decide (v*u < 0) && walkSigned t u ts

def checkSigned (d : ℕ) : List (Sample×ℤ) → Bool
  | [] => false
  | (s,v)::ts => ts.length == d && s.valid && walkSigned s v ts

private theorem walk_map (sig : Sample → ℤ) (s : Sample) (v : ℤ) (ts : List Sample) :
    walkSigned s v (ts.map fun t => (t,sig t)) = walk sig s v ts := by
  induction ts generalizing s v with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons,walkSigned,walk,ih]

private theorem checkSigned_map (sig : Sample → ℤ) (d : ℕ) (xs : List Sample) :
    checkSigned d (xs.map fun s => (s,sig s)) = checkWith sig d xs := by
  cases xs with
  | nil => rfl
  | cons s ts => simp only [List.map_cons, List.length_map, checkSigned,checkWith,walk_map]

/-- The runtime grouping only changes how the common remainders are computed. -/
def checkBatch (E : ℕ) (cs : List ℤ) (d : ℕ) (t : ProbeBatch) : Bool :=
  let w := width E cs
  let n := cs.length
  let rev := cs.reverse
  let pairs := signedBatch w E n cs rev (pack w cs) (pack w rev) t
  boundOK w E n (absSum cs) && checkSigned d pairs

theorem checkBatch_eq (E : ℕ) (cs : List ℤ) (d : ℕ) (t : ProbeBatch) :
    checkBatch E cs d t = check E cs d t.samples := by
  simp only [checkBatch,check,signedBatch_eq,checkSigned_map,checkedSign]

theorem column_of_batched_clipped {k i : ℕ} {row : List (List ℤ)} {cs : List ℤ} {t : ProbeBatch}
    (hr : Rows.clipped k = row) (hi : i ≤ k) (hN : 2*k-i < 400) (he : (row.getD i []).tail = cs)
    (hc : checkBatch 40 cs (2*(k-i)+i-1) t = true) : ColumnCertificate k i :=
  column_of_clipped hr hi hN he ((checkBatch_eq ..) ▸ hc)

end GLZ.ModularNumbers
