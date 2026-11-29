module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-! Integer arithmetic shared by proof checking and the polynomial soundness
theorems. A concrete certificate can be reduced by the kernel without loading
the analytic development. -/

@[expose] public section

namespace GLZ.Rows

def stepTail (d j : ℕ) (a : ℤ) : List ℤ → List ℤ
  | [] => [((d : ℤ)-j)*a]
  | b :: bs => ((j+1 : ℤ)*b + ((d : ℤ)-j)*a) :: stepTail d (j+1) b bs

def step (d : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: cs => 0 :: stepTail d 0 a cs

def addLists (cs ds : List ℤ) : List ℤ :=
  cs.zipWithAll (fun a b => a.getD 0 + b.getD 0) ds

def column (k i : ℕ) (kept deleted : List ℤ) : List ℤ :=
  step (3*k-i-1) (addLists (step (3*k-i-2) kept) deleted)

def next (k : ℕ) (prev : List (List ℤ)) : List (List ℤ) :=
  List.ofFn (n := k+2) fun i => column (k+1) i (prev.getD i [])
    (if i.val=0 then [] else prev.getD (i.val-1) [])

def table : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k+1 => next k (table k)

end GLZ.Rows

namespace GLZ.Dyadic

/-- The mantissa and the binary denominator exponent of a nonnegative dyadic. -/
structure Point where
  mantissa : ℕ
  exponent : ℕ
deriving DecidableEq, Repr, Inhabited

def Point.den (q : Point) : ℤ := 2 ^ q.exponent

/-- The integer scale is shared by all coefficients, so no denominator grows with degree. -/
def rounded (scale : ℤ) (q : Point) : List ℤ → ℤ
  | [] => 0
  | a :: cs => scale * a - ((q.mantissa : ℤ) * rounded scale q cs) / q.den

/-- Return a certified strict sign, or zero if the error interval contains zero. -/
def sign (scale : ℤ) (q : Point) (cs : List ℤ) : ℤ :=
  let v := rounded scale q cs
  if (cs.length : ℤ) < v then 1 else if v < -(cs.length : ℤ) then -1 else 0

inductive Sample where
  | inner (q : Point)
  | outer (q : Point)
deriving Repr, Inhabited

def Sample.num : Sample → ℤ
  | .inner q => -(q.mantissa : ℤ)
  | .outer q => -q.den

def Sample.den : Sample → ℤ
  | .inner q => q.den
  | .outer q => q.mantissa

def Sample.valid : Sample → Bool
  | .inner q => decide ((q.mantissa : ℤ) ≤ q.den)
  | .outer q => decide (0 < q.mantissa ∧ (q.mantissa : ℤ) ≤ q.den)

/-- The parity factor restores the sign of the original polynomial when the
reciprocal chart is used. The supplied reversed list is shared across probes. -/
def Sample.signed (scale : ℤ) (cs rev : List ℤ) : Sample → ℤ
  | .inner q => sign scale q cs
  | .outer q => (-1 : ℤ)^(cs.length-1) * sign scale q rev

/-- Each selected sample is evaluated once; a new pair must be increasingly
ordered in the real variable and have opposite nonzero certified signs. -/
def brackets (scale : ℤ) (cs rev : List ℤ) (s : Sample) (v : ℤ) : List Sample → Bool
  | [] => true
  | t :: ts =>
    let w := t.signed scale cs rev
    t.valid && decide (s.num*t.den < t.num*s.den) && decide (v*w < 0) &&
      brackets scale cs rev t w ts

def check (scale : ℤ) (cs : List ℤ) (d : ℕ) (xs : List Sample) : Bool :=
  match xs with
  | [] => false
  | s :: ts =>
    let rev := cs.reverse
    ts.length == d && s.valid && brackets scale cs rev s (s.signed scale cs rev) ts

/-- Positions in the certificate are ordered by increasing absolute value.
Reversal gives the increasing real points used by the intermediate value theorem. -/
def positions (grid : List Point) : List Sample :=
  .inner ⟨0,0⟩ :: (grid.map .inner ++ [.inner ⟨1,0⟩] ++ grid.reverse.map .outer)

def select (grid : List Point) (mask : ℕ) : List Sample :=
  ((positions grid).zipIdx.filterMap (fun (s,j) => if mask.testBit j then some s else none)).reverse

/-- The integer scale only affects whether an enclosure resolves a sign. -/
def scale : ℤ := 2^64

def orderCheck (k first : ℕ) (grid : List Point) (masks : List ℕ) : Bool :=
  let row := Rows.table k
  (List.range (k-first)).all fun j =>
    let i := first+j
    check scale ((row.getD i []).tail) (2*(k-i)+i-1) (select grid (masks.getD j 0))

end GLZ.Dyadic
