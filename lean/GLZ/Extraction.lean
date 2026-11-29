module

public import GLZ.Diagonal
public import GLZ.HalfPlane

/-! Coefficient extraction from the whole real pencil, using univariate
factorization, continuation of roots off the real axis and Gauss–Lucas. -/

@[expose] public section

namespace GLZ

open Polynomial Set Filter
open scoped Topology ComplexConjugate

private noncomputable def value (f : ℕ → ℂ[X]) (d : ℕ) (x y : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (d+1), (f h).eval x * y^h

private theorem value_cont {T : Type*} [TopologicalSpace T] (f : ℕ → ℂ[X]) (d : ℕ)
    {x y : T → ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => value f d (x t) (y t)) := by
  unfold value
  fun_prop

/-- A form of the factorization bound that also controls limits with roots at infinity. -/
private def Comparison (f : ℕ → ℂ[X]) (d D : ℕ) : Prop :=
  ∀ (c : ℝ) (w z : ℂ), z.im ≠ 0 →
    ‖value f d w (c*(1-w))‖ ≤
    (1 + ‖w-z‖ / |z.im|)^D * ‖value f d z (c*(1-z))‖

private theorem at_zero_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ≠ 0, f t ≤ g t) : f 0 ≤ g 0 := by
  apply le_of_tendsto_of_tendsto (b := 𝓝[≠] (0:ℝ)) hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact hn.mono h

/-- The section at x=1 inherits real-rootedness, even though the degree of a
pencil polynomial may drop in this limit. -/
private theorem section_is_real {f d D} (cmp : Comparison f d D)
    (h0 : value f d 1 0 ≠ 0) (z : ℂ) (hz : value f d 1 z = 0) : z.im = 0 := by
  by_contra hn
  let B := (1 + ‖z‖ / |z.im|)^D
  have bounds (t : ℝ) (ht : t ≠ 0) : ‖value f d 1 0‖ ≤ B * ‖value f d (1-t*z) z‖ := by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
    have hi : (1-(t:ℂ)*z).im = -(t*z.im) := by simp [Complex.mul_im]
    have e := cmp t⁻¹ 1 (1-t*z) (by rw [hi]; exact neg_ne_zero.mpr (mul_ne_zero ht hn))
    have he : ((t⁻¹ : ℝ):ℂ) * (1 - (1-t*z)) = z := by push_cast; rw [sub_sub_cancel]; field_simp
    rw [he, sub_self, mul_zero, sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hi, abs_neg, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr ht)] at e
    exact e
  have hh := at_zero_le (f := fun _ => ‖value f d 1 0‖)
    (g := fun t => B * ‖value f d (1-t*z) z‖) continuous_const
    (continuous_const.mul ((value_cont f d (by fun_prop) continuous_const).norm)) bounds
  simp [hz, h0] at hh

private noncomputable def reversedValue (f : ℕ → ℂ[X]) (d : ℕ) (t x : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (d+1), t^(d-h) * (f h).eval x * (1-x)^h

private theorem reversed_zero (f : ℕ → ℂ[X]) (d : ℕ) (x : ℂ) :
    reversedValue f d 0 x = (f d).eval x * (1-x)^d := by
  classical
  rw [reversedValue, Finset.sum_eq_single d]
  · simp
  · intro h hh he
    have hd := Finset.mem_range.mp hh
    simp [show d-h ≠ 0 by omega]
  · simp

private theorem reversed_nonzero (f : ℕ → ℂ[X]) (d : ℕ) (x t : ℂ) (ht : t ≠ 0) :
    reversedValue f d t x = t^d * value f d x (t⁻¹*(1-x)) := by
  rw [reversedValue, value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hd : h ≤ d := by simpa using Finset.mem_range.mp hh
  have he : t^d * (t⁻¹)^h = t^(d-h) := by
    rw [← Nat.sub_add_cancel hd, pow_add, Nat.sub_add_cancel hd, inv_pow]
    field_simp
  rw [mul_pow, ← he]
  ring

private theorem highest_nonzero {f d D} (cmp : Comparison f d D) (h0 : (f d).eval 0 ≠ 0)
    {z : ℂ} (hz : z.im ≠ 0) : (f d).eval z ≠ 0 := by
  intro hbad
  let B := (1 + ‖(0:ℂ)-z‖ / |z.im|)^D
  have cont (x : ℂ) : Continuous (fun t : ℝ => ‖reversedValue f d t x‖) := by
    unfold reversedValue
    fun_prop
  have hh := at_zero_le (f := fun t : ℝ => ‖reversedValue f d t 0‖)
    (g := fun t => B * ‖reversedValue f d t z‖) (cont 0) (continuous_const.mul (cont z)) (by
      intro t ht
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
      rw [reversed_nonzero _ _ _ _ ht', reversed_nonzero _ _ _ _ ht', norm_mul, norm_mul,
        mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [Complex.ofReal_inv] using cmp t⁻¹ 0 z hz)
  simp [reversed_zero, hbad, h0] at hh

private noncomputable def vertical (f : ℕ → ℂ[X]) (d : ℕ) (x v : ℂ) : ℂ[X] :=
  ∑ h ∈ Finset.range (d+1), monomial h ((f h).eval x * v^h)

private theorem vertical_eval (f : ℕ → ℂ[X]) (d : ℕ) (x v w : ℂ) :
    (vertical f d x v).eval w = value f d x (v*w) := by
  simp [vertical, value, eval_finsetSum, eval_monomial, mul_pow, mul_assoc]

private theorem vertical_coeff (f : ℕ → ℂ[X]) (d h : ℕ) (x v : ℂ) :
    (vertical f d x v).coeff h = if h ≤ d then (f h).eval x * v^h else 0 := by
  classical
  rw [vertical, finsetSum_coeff]
  by_cases hh : h ≤ d
  · rw [ite_eq_left hh, Finset.sum_eq_single h]
    · exact coeff_monomial_same ..
    · intro b _ hb; exact coeff_monomial_of_ne _ hb.symm
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hh]
    exact Finset.sum_eq_zero fun b hb => coeff_monomial_of_ne _ (by
      have := Finset.mem_range.mp hb; omega)

private theorem vertical_degree {f d x v} (h : (f d).eval x ≠ 0) (hv : v ≠ 0) :
    (vertical f d x v).natDegree = d := by
  apply le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by
    simp [vertical_coeff, show ¬ j ≤ d by omega]))
  apply le_natDegree_of_ne_zero
  simpa [vertical_coeff] using mul_ne_zero h (pow_ne_zero d hv)

/-- Move x along the segment from 1 to z. For positive segment parameter a
real marked root would be a nonreal root of the corresponding real pencil. -/
private theorem extract_above {f d D} (cmp : Comparison f d D)
    (line : ∀ (c : ℝ) (z : ℂ), z.im ≠ 0 → value f d z (c*(1-z)) ≠ 0)
    (positive : ∀ y : ℝ, 0 ≤ y → value f d 1 y ≠ 0)
    (top0 : (f d).eval 0 ≠ 0) (top1 : (f d).eval 1 ≠ 0) {z : ℂ} (hz : 0 < z.im)
    (h : ℕ) (hh : h ≤ d) : (f h).eval z ≠ 0 := by
  classical
  let v : ℂ := 1-z
  have hvim : v.im < 0 := by simpa [v] using hz
  have hv : v ≠ 0 := by intro he; simp [he] at hvim
  let x (t : Icc (0:ℝ) 1) : ℂ := 1 - (t.val : ℂ)*v
  let p (t : Icc (0:ℝ) 1) := vertical f d (x t) v
  let t₀ : Icc (0:ℝ) 1 := ⟨0, by simp⟩
  let t₁ : Icc (0:ℝ) 1 := ⟨1, by simp⟩
  have x₀ : x t₀ = 1 := by simp [x, t₀]
  have x₁ : x t₁ = z := by simp [x, t₁, v]
  have xIm (t : Icc (0:ℝ) 1) (ht : t.val ≠ 0) : (x t).im ≠ 0 := by
    simpa [x, Complex.mul_im] using mul_ne_zero ht hvim.ne
  have lead (t : Icc (0:ℝ) 1) : (f d).eval (x t) ≠ 0 := by
    by_cases ht : t.val = 0
    · simpa [x, ht] using top1
    · exact highest_nonzero cmp top0 (xIm t ht)
  have deg (t) : (p t).natDegree = d := vertical_degree (lead t) hv
  have nz (t) : p t ≠ 0 := by
    intro he
    have hc := congrArg (fun q : ℂ[X] => q.coeff d) he
    simp [p, vertical_coeff, lead t, hv] at hc
  have contX : Continuous x := by unfold x; fun_prop
  have initial : Below (p t₀) := by
    intro w hw
    change (vertical f d (x t₀) v).eval w = 0 at hw
    rw [vertical_eval, x₀] at hw
    have h0 : value f d 1 0 ≠ 0 := by simpa using positive 0 le_rfl
    have hr := section_is_real cmp h0 (v*w) hw
    have hreal : (((v*w).re : ℝ) : ℂ) = v*w := Complex.ext rfl (by simpa using hr.symm)
    have hneg : (v*w).re < 0 := by
      by_contra! hb
      exact positive _ hb (hreal.symm ▸ hw)
    have he : w = (v*w)/v := by field_simp
    nth_rw 1 [he]
    rw [Complex.div_im, hr, zero_mul, zero_div, zero_sub]
    exact neg_lt_zero.mpr (div_pos (mul_pos_of_neg_of_neg hneg hvim) (Complex.normSq_pos.mpr hv))
  have noReal (t : Icc (0:ℝ) 1) (w : ℂ) (hw : (p t).eval w = 0) : w.im ≠ 0 := by
    by_cases ht : t.val = 0
    · have ht₀ : t = t₀ := Subtype.ext ht
      subst t
      exact (initial w hw).ne
    · intro hwi
      have hwr : (w.re : ℂ) = w := Complex.ext rfl (by simpa using hwi.symm)
      have ht' : (t.val : ℂ) ≠ 0 := by exact_mod_cast ht
      have he : ((w.re/t.val : ℝ):ℂ)*(1-x t) = v*w := by
        push_cast
        rw [hwr]
        dsimp [x]
        rw [sub_sub_cancel]
        field_simp
      apply line (w.re/t.val) (x t) (xIm t ht)
      rwa [he, ← vertical_eval]
  have co (j : ℕ) : Continuous (fun t => (p t).coeff j) := by
    simp only [p, vertical_coeff]
    split <;> fun_prop
  have ev : Continuous (fun q : Icc (0:ℝ) 1 × ℂ => (p q.1).eval q.2) := by
    simp only [p, vertical_eval]
    apply value_cont
    · exact contX.comp continuous_fst
    · fun_prop
  have hout := below_through_family p d deg nz co ev noReal t₀ initial t₁
  have hc := hout.coeff_ne (show h ≤ (p t₁).natDegree by rw [deg]; exact hh)
  exact (mul_ne_zero_iff.mp (by simpa [p, vertical_coeff, hh, x₁] using hc :
      (f h).eval z * v^h ≠ 0)).1

private noncomputable def row (N h : ℕ) : ℂ[X] :=
  (reduced h (N-2*h)).map (Int.castRingHom ℂ)

private theorem row_at_real (N h : ℕ) (r : ℝ) :
    (row N h).eval (r:ℂ) = ((reduced h (N-2*h)).eval₂ (Int.castRingHom ℝ) r : ℝ) := by
  rw [row, eval_map]
  have he := Polynomial.hom_eval₂ (reduced h (N-2*h)) (Int.castRingHom ℝ) Complex.ofRealHom r
  rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ
    from Subsingleton.elim _ _] at he
  exact he.symm

private theorem pencil_complex_eval (N : ℕ) (c : ℝ) (z : ℂ) :
    ((pencil N c).map Complex.ofRealHom).eval z =
    value (row N) (N/2) z (c*(1-z)) := by
  rw [pencil_eq_sum, Polynomial.map_sum, eval_finsetSum]
  unfold value
  apply Finset.sum_congr rfl
  intro h _
  simp [row, Polynomial.map_map, show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _]

theorem pencil_natDegree_le (N : ℕ) (c : ℝ) : (pencil N c).natDegree ≤ N+N/2 := by
  rw [pencil_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro h hh
  have hi := Finset.mem_range.mp hh
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · apply natDegree_map_le.trans
    rw [reduced, natDegree_divX_eq_natDegree_tsub_one, numerator_natDegree]
    omega
  · have he : (C c * (1-X) : ℝ[X]).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      simp only [natDegree_C, zero_add]
      exact (natDegree_sub_le _ _).trans (by simp)
    exact (natDegree_pow_le_of_le h he).trans (by omega)

private theorem row_one_positive (N : ℕ) (hN : 0 < N) (y : ℝ) (hy : 0 ≤ y) :
    value (row N) (N/2) 1 y ≠ 0 := by
  let b (h : ℕ) := (reduced h (N-2*h)).eval₂ (Int.castRingHom ℝ) 1
  have pos (h : ℕ) (hh : h < N/2+1) : 0 < b h :=
    (reduced_shape h (N-2*h) (by omega)).eval_pos zero_lt_one
  have hs : 0 < ∑ h ∈ Finset.range (N/2+1), b h * y^h := by
    apply Finset.sum_pos'
    · intro h hh; exact mul_nonneg (pos h (Finset.mem_range.mp hh)).le (pow_nonneg hy h)
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using pos 0 (by omega)⟩
  have he : value (row N) (N/2) 1 y = ((∑ h ∈ Finset.range (N/2+1), b h * y^h : ℝ) : ℂ) := by
    unfold value
    push_cast
    apply Finset.sum_congr rfl
    intro h _
    change (row N h).eval ((1:ℝ):ℂ) * _ = _
    rw [row_at_real]
  rw [he]
  exact_mod_cast hs.ne'

/-- Extraction on one diagonal from real-rootedness of every real spectral line.
The conclusion concerns the actual integer numerator, including its factor X. -/
theorem realRooted_of_pencils (h i : ℕ) (hk : 0 < h+i)
    (lines : ∀ c : ℝ, (pencil (2*h+i) c).Splits) : RealRooted (numerator h i) := by
  let N := 2*h+i
  have hN : 0 < N := by dsimp [N]; omega
  have hh : h ≤ N/2 := by dsimp [N]; omega
  have idel : N-2*h = i := by dsimp [N]; omega
  have rr (c : ℝ) (z : ℂ) (hz : ((pencil N c).map Complex.ofRealHom).eval z = 0) : z.im = 0 := by
    have hne : pencil N c ≠ 0 := by
      intro he; simpa [he] using pencil_at_one_pos N hN c
    obtain ⟨r, hr⟩ := (lines c).mem_range_of_isRoot hne (show _ from hz)
    exact hr ▸ Complex.ofReal_im r
  have cmp : Comparison (row N) (N/2) (N+N/2) := by
    intro c w z hz
    simpa only [pencil_complex_eval] using real_eval_comparison (rr c)
      (natDegree_map_le.trans (pencil_natDegree_le N c)) w z hz
  have line (c : ℝ) (z : ℂ) (hz : z.im ≠ 0) : value (row N) (N/2) z (c*(1-z)) ≠ 0 :=
    fun he => hz (rr c z ((pencil_complex_eval ..).trans he))
  have hk' : 0 < N/2+(N-2*(N/2)) := by omega
  have top0 : (row N (N/2)).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, row, coeff_map, reduced_constant _ _ hk']
    change (((N/2+(N-2*(N/2))).choose (N-2*(N/2)) : ℕ) : ℂ) ≠ 0
    exact_mod_cast (Nat.choose_pos (by omega : N-2*(N/2) ≤ N/2+(N-2*(N/2)))).ne'
  have top1 : (row N (N/2)).eval 1 ≠ 0 := by
    change (row N (N/2)).eval ((1:ℝ):ℂ) ≠ 0
    rw [row_at_real]
    exact_mod_cast ((reduced_shape _ _ hk').eval_pos (by norm_num : (0:ℝ)<1)).ne'
  have hu (z : ℂ) (hz : 0 < z.im) : ((reduced h i).map (Int.castRingHom ℂ)).eval z ≠ 0 := by
    simpa only [row, idel] using extract_above cmp line (row_one_positive N hN) top0 top1 hz h hh
  intro z hz
  rw [← X_mul_reduced _ _ hk, Polynomial.map_mul, map_X, eval_mul, eval_X] at hz
  rcases mul_eq_zero.mp hz with rfl | hz
  · rfl
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have he := Polynomial.hom_eval₂ (reduced h i) (Int.castRingHom ℂ) (starRingEnd ℂ) z
      rw [show (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ
        from Subsingleton.elim _ _] at he
      rw [eval_map] at hz
      exact hu (conj z) (by simpa using hneg) (by rw [eval_map, ← he, hz, map_zero])
    · exact hu z hpos hz

end GLZ
