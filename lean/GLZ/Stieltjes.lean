module

public import GLZ.HalfPlane
public import Mathlib.Analysis.RCLike.Lemmas

/-! A half-plane argument for a pair of real polynomials. A shift to a
strictly negative base point allows the polynomials to have common zeros. -/

@[expose] public section

namespace GLZ

open Polynomial Set Filter
open scoped Topology ComplexConjugate

/-- The real pencil excludes every simultaneous upper-half-plane input. -/
def ProperPair (p q : ℝ[X]) : Prop :=
  ∀ z u : ℂ, 0 < z.im → 0 < u.im → aeval z p ≠ u * aeval z q

private theorem ProperPair.lower {p q} (H : ProperPair p q) {z u : ℂ}
    (hz : z.im < 0) (hu : u.im < 0) : aeval z p ≠ u * aeval z q := by
  intro he
  apply H (conj z) (conj u) (by simpa using hz) (by simpa using hu)
  rw [aeval_conj, aeval_conj, he, map_mul]

private theorem at_real (p : ℝ[X]) (x : ℝ) : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) :=
  aeval_ofReal p x

private noncomputable def shifted (p : ℝ[X]) (a : ℝ) : ℂ[X] :=
  (p.map Complex.ofRealHom).comp (X + C (a : ℂ))

private theorem shifted_eval (p : ℝ[X]) (a : ℝ) (z : ℂ) :
    (shifted p a).eval z = aeval ((a : ℂ) + z) p := by
  simp only [shifted, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def, add_comm]
  rfl

private noncomputable def rayPoly (p q : ℝ[X]) (a : ℝ) (u v : ℂ) : ℂ[X] :=
  (shifted p a).comp (C u * X) - C v * (X * (shifted q a).comp (C u * X))

private theorem ray_eval (p q : ℝ[X]) (a : ℝ) (u v t : ℂ) :
    (rayPoly p q a u v).eval t =
      aeval ((a:ℂ)+t*u) p - t*v*aeval ((a:ℂ)+t*u) q := by
  simp only [rayPoly, eval_sub, eval_comp, eval_mul, eval_C, eval_X, shifted_eval]
  rw [mul_comm u t]
  ring

private theorem ray_degree {p q : ℝ[X]} (hd : p.natDegree ≤ q.natDegree) (hq : q ≠ 0)
    (a : ℝ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (rayPoly p q a u v).natDegree = q.natDegree+1 := by
  have d (f : ℝ[X]) : ((shifted f a).comp (C u * X)).natDegree = f.natDegree := by
    simp [shifted, natDegree_comp, natDegree_C_mul hu,
      natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective]
  have nz : (shifted q a).comp (C u * X) ≠ 0 := by
    intro h
    have e := (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hu)).mp h
    exact (comp_X_add_C_ne_zero_iff.mpr ((Polynomial.map_ne_zero_iff (f := Complex.ofRealHom) Complex.ofReal_injective).mpr hq)) e
  rw [rayPoly, natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul hv, natDegree_X_mul nz, d]
  rw [natDegree_C_mul hv, natDegree_X_mul nz, d, d]
  omega

private theorem ray_below {p q : ℝ[X]} (H : ProperPair p q)
    (hd : p.natDegree ≤ q.natDegree) (hq : q ≠ 0)
    (sign : ∀ x : ℝ, x < 0 → 0 < p.eval x * q.eval x)
    {a : ℝ} (ha : a < 0) {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    Below (rayPoly p q a u v) := by
  let interp (w : ℂ) (t : Icc (0:ℝ) 1) : ℂ := (1-(t.val:ℂ))*Complex.I + t.val*w
  let family (t : Icc (0:ℝ) 1) := rayPoly p q a (interp u t) (interp v t)
  let t₀ : Icc (0:ℝ) 1 := ⟨0,by simp⟩
  let t₁ : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  have pos (w : ℂ) (hw : 0 < w.im) (t : Icc (0:ℝ) 1) : 0 < (interp w t).im := by
    have ht := t.property
    simp [interp, Complex.mul_im]
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h]
    · linarith [mul_pos h hw, ht.2]
  have deg (t) : (family t).natDegree = q.natDegree+1 := ray_degree hd hq a
    (fun he => (pos u hu t).ne' (by simp [he])) (fun he => (pos v hv t).ne' (by simp [he]))
  have co (j : ℕ) : Continuous (fun t => (family t).coeff j) := by
    cases j <;> simp only [family, rayPoly, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, comp_C_mul_X_coeff, interp] <;> fun_prop
  have ev : Continuous (fun t : Icc (0:ℝ) 1 × ℂ => (family t.1).eval t.2) := by
    simp only [family, ray_eval, interp]
    fun_prop
  have noReal (t : Icc (0:ℝ) 1) (w : ℂ) (hw : (family t).eval w = 0) : w.im ≠ 0 := by
    intro hwi
    obtain ⟨b,rfl⟩ : ∃ b : ℝ, (b:ℂ) = w := ⟨w.re, Complex.ext rfl (by simpa using hwi.symm)⟩
    rw [show family t = _ from rfl, ray_eval, sub_eq_zero] at hw
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact H.lower (by simpa using mul_neg_of_neg_of_pos hb (pos u hu t))
        (by simpa using mul_neg_of_neg_of_pos hb (pos v hv t)) hw
    · have h := sign a ha
      have he : aeval (a:ℂ) p = 0 := by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hw
      rw [at_real, Complex.ofReal_eq_zero] at he
      simp [he] at h
    · exact H _ _ (by simpa using mul_pos hb (pos u hu t))
        (by simpa using mul_pos hb (pos v hv t)) hw
  have start : Below (family t₀) := by
    intro w hw
    simp only [family, ray_eval, interp, t₀, Complex.ofReal_zero, sub_zero, one_mul,
      zero_mul, add_zero, sub_eq_zero] at hw
    have wi : (w*Complex.I).im = 0 := by
      rcases lt_trichotomy (w*Complex.I).im 0 with hh | hh | hh
      · exact (H.lower (by simpa using hh) hh hw).elim
      · exact hh
      · exact (H _ _ (by simpa using hh) hh hw).elim
    let r := (w*Complex.I).re
    have eqr : (r:ℂ) = w*Complex.I := Complex.ext rfl (by simpa using wi.symm)
    rw [← eqr, ← Complex.ofReal_add, at_real, at_real, ← Complex.ofReal_mul] at hw
    have hr := Complex.ofReal_injective hw
    have hpos : 0 < r := by
      by_contra! h
      have hh := sign (a+r) (by linarith)
      rw [hr] at hh
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (q.eval (a+r)))]
    simpa [r] using hpos
  have nonzero (t : Icc (0:ℝ) 1) : family t ≠ 0 := by
    intro h
    have e := deg t
    simp [h] at e
  have out := below_through_family family (q.natDegree+1) deg nonzero co ev noReal t₀ start t₁
  simpa [family, interp, t₁] using out

/-- For an equal-degree properly positioned pair with the same strict sign on
the negative axis, dividing the quotient by x preserves the half-plane bound. -/
theorem ProperPair.mul_variable {p q : ℝ[X]} (H : ProperPair p q)
    (hd : p.natDegree ≤ q.natDegree) (hq : q ≠ 0)
    (sign : ∀ x : ℝ, x < 0 → 0 < p.eval x * q.eval x) :
    ∀ z w : ℂ, 0 < z.im → 0 < w.im → aeval z p ≠ z*w*aeval z q := by
  intro z w hz hw he
  let U (e : ℝ) : ℂ := 1+(e:ℂ)*Complex.I
  let T (e : ℝ) : ℂ := (z+e)/U e
  let V (e : ℝ) : ℂ := z*w/T e
  have zne : z ≠ 0 := fun hh => hz.ne' (by simp [hh])
  have t0 : T 0 = z := by simp [T,U]
  have v0 : V 0 = w := by simp [V,t0,zne]
  have ct : ContinuousAt T 0 := by unfold T U; fun_prop (disch := simp)
  have cv : ContinuousAt V 0 := continuousAt_const.div ct (t0 ▸ zne)
  have et : ∀ᶠ e in 𝓝 (0:ℝ), 0 < (T e).im :=
    continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp ct) (by simpa [t0] using hz)
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), 0 < (V e).im :=
    continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp cv) (by simpa [v0] using hw)
  obtain ⟨e, ⟨hte, hve⟩, hpe⟩ := ((et.and ev).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioi 0) |>.exists
  have hue : 0 < (U e).im := by simpa [U] using hpe
  have hU : U e ≠ 0 := fun hh => hue.ne' (by simp [hh])
  have hT : T e ≠ 0 := fun hh => hte.ne' (by simp [hh])
  have h1 : ((-e:ℝ):ℂ) + T e * U e = z := by simp [T, hU]
  have h2 : T e * V e = z*w := by dsimp [V]; field_simp
  exact (not_lt_of_ge hte.le) (ray_below H hd hq sign (neg_lt_zero.mpr hpe) hue hve (T e)
    (by rw [ray_eval, h1, h2, sub_eq_zero]; exact he))

end GLZ
