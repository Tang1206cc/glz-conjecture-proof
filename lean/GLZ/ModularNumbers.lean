module

public import GLZ.Arithmetic

/-! Executable integer operations for evaluation at many dyadics with a common
packed coefficient word. All external inputs to these operations are literals. -/

@[expose] public section

namespace GLZ.ModularNumbers

open GLZ.Dyadic

def pack (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: cs => a + (pack w cs <<< w)

def absSum (cs : List ℤ) : ℕ := cs.foldl (fun n a => n+a.natAbs) 0

def width (E : ℕ) (cs : List ℤ) : ℕ := (absSum cs).log2 + 2 + E*cs.length

def residueValue (w n : ℕ) (word : ℤ) (q : Point) : ℤ :=
  let M : ℤ := ((1:ℤ) <<< (w+q.exponent)) + q.mantissa
  let r := (((word % M) <<< (q.exponent*n)) % M)
  if 2*r < M then r else r-M

def rawSign (w E n : ℕ) (cs : List ℤ) (word : ℤ) (q : Point) : ℤ :=
  if q.exponent ≤ E then (residueValue w n word q).sign else Dyadic.sign scale q cs

def chartSign (n : ℕ) (f g : Point → ℤ) : Sample → ℤ
  | .inner q => f q
  | .outer q => (-1:ℤ)^(n-1)*g q

def walk (sig : Sample → ℤ) (s : Sample) (v : ℤ) : List Sample → Bool
  | [] => true
  | t::ts =>
    let u := sig t
    t.valid && decide (s.num*t.den < t.num*s.den) && decide (v*u < 0) && walk sig t u ts

def checkWith (sig : Sample → ℤ) (d : ℕ) : List Sample → Bool
  | [] => false
  | s::ts => ts.length == d && s.valid && walk sig s (sig s) ts

def boundOK (w E n m : ℕ) : Bool := decide ((2*m <<< (E*n)) < (1 <<< w))

def check (E : ℕ) (cs : List ℤ) (d : ℕ) (xs : List Sample) : Bool :=
  let w := width E cs
  let rev := cs.reverse
  let n := cs.length
  let a := rawSign w E n cs (pack w cs)
  let b := rawSign w E n rev (pack w rev)
  boundOK w E n (absSum cs) && checkWith (chartSign n a b) d xs

def ColumnCertificate (k i : ℕ) : Prop :=
  ∃ xs : List Sample, check 40 ((Rows.table k).getD i []).tail (2*(k-i)+i-1) xs = true

theorem column_of_checkpoint {k i : ℕ} {row : List (List ℤ)} {cs : List ℤ} {xs : List Sample}
    (hr : Rows.table k = row) (he : (row.getD i []).tail = cs)
    (hc : check 40 cs (2*(k-i)+i-1) xs = true) : ColumnCertificate k i := by
  refine ⟨xs, ?_⟩
  rw [hr,he]
  exact hc

end GLZ.ModularNumbers
