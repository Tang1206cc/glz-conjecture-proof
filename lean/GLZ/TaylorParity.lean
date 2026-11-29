module

public import GLZ.IntegratedTaylor
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The even and odd Taylor terms of an entire function are exact
projections using the values at opposite arguments. -/

@[expose] public section

namespace GLZ

theorem taylorCoeffZero_parity_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ)
    {e : ℕ} (he : e ≤ 1) :
    HasSum (fun k => z^(2*k+e)*taylorCoeffZero f (2*k+e))
      ((f z+(-1:ℂ)^e*f (-z))/2) := by
  let a (n : ℕ) := z^n*taylorCoeffZero f n
  let b (n : ℕ) := (-z)^n*taylorCoeffZero f n
  have h := taylorCoeffZero_hasSum hf z
  have h' := taylorCoeffZero_hasSum hf (-z)
  have s₀ : Summable (fun k => a (2*k)) :=
    h.summable.comp_injective (by intro x y hxy; change 2*x = 2*y at hxy; omega)
  have s₁ : Summable (fun k => a (2*k+1)) :=
    h.summable.comp_injective (by intro x y hxy; change 2*x+1 = 2*y+1 at hxy; omega)
  let v₀ := ∑' k, a (2*k)
  let v₁ := ∑' k, a (2*k+1)
  have A : HasSum a (v₀+v₁) := s₀.hasSum.even_add_odd s₁.hasSum
  have negEven (k : ℕ) : (-z)^(2*k) = z^(2*k) := by rw [pow_mul,pow_mul,neg_sq]
  have b₀ (k : ℕ) : a (2*k) = b (2*k) := by dsimp [a,b]; rw [negEven]
  have b₁ (k : ℕ) : -a (2*k+1) = b (2*k+1) := by
    dsimp [a,b]
    rw [pow_succ,pow_succ,negEven]
    ring
  have B : HasSum b (v₀+(-v₁)) :=
    (s₀.hasSum.congr_fun (fun k => (b₀ k).symm)).even_add_odd
      (s₁.hasSum.neg.congr_fun (fun k => (b₁ k).symm))
  have p : v₀+v₁ = f z := A.unique h
  have q : v₀+(-v₁) = f (-z) := B.unique h'
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · have v : v₀ = (f z+(-1:ℂ)^0*f (-z))/2 := by rw [← p,← q]; ring
    simpa only [← v,add_zero] using (s₀.hasSum : HasSum (fun k => a (2*k)) v₀)
  · have v : v₁ = (f z+(-1:ℂ)^1*f (-z))/2 := by rw [← p,← q]; ring
    simpa only [← v] using (s₁.hasSum : HasSum (fun k => a (2*k+1)) v₁)

end GLZ
