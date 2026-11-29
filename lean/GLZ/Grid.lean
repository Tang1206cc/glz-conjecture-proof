module

public import GLZ.Dyadic
public import GLZ.ModularNumbers
public import GLZ.Diagonal

/-! Strict sign certificates on the negative axis, using direct and reciprocal
dyadic coordinates. The reciprocal identity also applies to lists with trailing
zero coefficients. -/

@[expose] public section

namespace GLZ.Dyadic

open Polynomial

noncomputable abbrev evaluate (cs : List ℤ) (x : ℝ) : ℝ :=
  (ofCoeffList cs).eval₂ (Int.castRingHom ℝ) x

private theorem evaluate_append (cs ds : List ℤ) (x : ℝ) :
    evaluate (cs++ds) x = evaluate cs x + x^cs.length * evaluate ds x := by
  induction cs with
  | nil => simp [evaluate,ofCoeffList_nil]
  | cons a cs ih =>
    simp only [List.cons_append, List.length_cons, evaluate, ofCoeffList_cons, eval₂_add,
      eval₂_C, eval₂_mul, eval₂_X, pow_succ] at *
    rw [ih]
    ring

private theorem reverse_aux (cs : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    evaluate cs.reverse x⁻¹ * x^cs.length = x * evaluate cs x := by
  induction cs with
  | nil => simp [evaluate,ofCoeffList_nil]
  | cons a cs ih =>
    rw [List.reverse_cons,evaluate_append,List.length_reverse,List.length_cons,pow_succ]
    have hu : (x⁻¹)^cs.length * x^cs.length = 1 := by rw [← mul_pow,inv_mul_cancel₀ hx,one_pow]
    simp only [evaluate,ofCoeffList_cons,ofCoeffList_nil,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,
      mul_zero,add_zero] at *
    linear_combination x*ih + (Int.castRingHom ℝ a)*x*hu

private theorem evaluate_reverse (a : ℤ) (cs : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    evaluate (a::cs).reverse x⁻¹ * x^cs.length = evaluate (a::cs) x := by
  have he := reverse_aux (a::cs) hx
  rw [List.length_cons,pow_succ,← mul_assoc,mul_comm x (evaluate (a::cs) x)] at he
  exact mul_right_cancel₀ hx he

noncomputable def Sample.real (s : Sample) : ℝ := s.num / (s.den : ℝ)

private theorem Sample.den_pos {s : Sample} (h : s.valid) : 0 < s.den := by
  cases s with
  | inner q => exact q.den_pos
  | outer q =>
    have ht : 0 < q.mantissa ∧ (q.mantissa : ℤ) ≤ q.den := of_decide_eq_true h
    change (0 : ℤ) < q.mantissa
    exact_mod_cast ht.1

theorem chartSign_sound {cs : List ℤ} {s : Sample} {f g : Point → ℤ}
    (hf : ∀ q : Point, (q.mantissa : ℤ) ≤ q.den → f q ≠ 0 →
      0 < (f q : ℝ)*evaluate cs (-q.mag))
    (hg : ∀ q : Point, (q.mantissa : ℤ) ≤ q.den → g q ≠ 0 →
      0 < (g q : ℝ)*evaluate cs.reverse (-q.mag))
    (hcs : cs ≠ []) (hv : s.valid) (hn : ModularNumbers.chartSign cs.length f g s ≠ 0) :
    0 < ((ModularNumbers.chartSign cs.length f g s : ℤ) : ℝ) * evaluate cs s.real := by
  cases s with
  | inner q =>
    have he : (Sample.inner q).real = -q.mag := by simp [Sample.real,Sample.num,Sample.den,Point.mag,neg_div]
    rw [he]
    exact hf q (of_decide_eq_true hv) hn
  | outer q =>
    have ht : 0 < q.mantissa ∧ (q.mantissa : ℤ) ≤ q.den := of_decide_eq_true hv
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have hq : 0 < q.mag := div_pos (by exact_mod_cast ht.1) hd
    have he : (Sample.outer q).real = (-q.mag)⁻¹ := by
      simp [Sample.real,Sample.num,Sample.den,Point.mag,inv_div,neg_div]
    obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil hcs
    have hn' : g q ≠ 0 := by
      intro hz
      exact hn (by simp only [ModularNumbers.chartSign,hz,mul_zero])
    have hv' := hg q ht.2 hn'
    have hr := evaluate_reverse a as (x := (-q.mag)⁻¹) (inv_ne_zero (neg_ne_zero.mpr hq.ne'))
    rw [inv_inv] at hr
    rw [he,← hr]
    simp only [ModularNumbers.chartSign,List.length_cons,Nat.add_one_sub_one,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one]
    have hp : (-1:ℝ)^as.length * ((-q.mag)⁻¹)^as.length = (q.mag⁻¹)^as.length := by
      rw [← mul_pow]; simp
    have combine : (-1:ℝ)^as.length * (g q : ℝ) *
        (evaluate (a::as).reverse (-q.mag) * ((-q.mag)⁻¹)^as.length) =
        ((g q : ℝ) * evaluate (a::as).reverse (-q.mag)) *
          (q.mag⁻¹)^as.length := by rw [← hp]; ring
    rw [combine]
    exact mul_pos hv' (pow_pos (inv_pos.mpr hq) _)

private theorem brackets_spec {cs : List ℤ} (sig : Sample → ℤ)
    (certificate : ∀ u : Sample, u.valid → sig u ≠ 0 → 0 < (sig u : ℝ)*evaluate cs u.real)
    {ts : List Sample} {s : Sample} (hs' : s.valid)
    (h : ModularNumbers.walk sig s (sig s) ts) :
    ∀ j : ℕ, j < ts.length →
      let a := (s::ts).getD j default
      let b := (s::ts).getD (j+1) default
      a.real < b.real ∧ evaluate cs a.real * evaluate cs b.real < 0 := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨⟨⟨ht,hab⟩,hv⟩,tail⟩ := Bool.and_eq_true_iff.mp h |>.imp_left (fun hh =>
      (Bool.and_eq_true_iff.mp hh).imp_left Bool.and_eq_true_iff.mp)
    have ho : s.num*t.den < t.num*s.den := of_decide_eq_true hab
    have signProd : sig s * sig t < 0 := of_decide_eq_true hv
    intro j hj
    cases j with
    | zero =>
      change s.real < t.real ∧ evaluate cs s.real * evaluate cs t.real < 0
      have hds : (0 : ℝ) < s.den := by exact_mod_cast Sample.den_pos hs'
      have hdt : (0 : ℝ) < t.den := by exact_mod_cast Sample.den_pos ht
      refine ⟨(div_lt_div_iff₀ hds hdt).mpr (by exact_mod_cast ho), ?_⟩
      have hn := mul_ne_zero_iff.mp signProd.ne
      have hp := mul_pos (certificate s hs' hn.1) (certificate t ht hn.2)
      rw [mul_mul_mul_comm] at hp
      have hn' : ((sig s : ℤ) : ℝ) *
          ((sig t : ℤ) : ℝ) < 0 := by exact_mod_cast signProd
      exact ((mul_pos_iff.mp hp).resolve_left (fun h => hn'.not_gt h.1)).2
    | succ j =>
      exact ih ht tail j (by simpa using hj)

theorem splits_of_oracle {cs : List ℤ} {d : ℕ} {xs : List Sample} {sig : Sample → ℤ}
    (certificate : ∀ u : Sample, u.valid → sig u ≠ 0 → 0 < (sig u : ℝ)*evaluate cs u.real)
    (hp : (ofCoeffList cs).map (Int.castRingHom ℝ) ≠ 0)
    (hd : ((ofCoeffList cs).map (Int.castRingHom ℝ)).natDegree = d) (hc : ModularNumbers.checkWith sig d xs) :
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).Splits ∧
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).roots.Nodup := by
  cases xs with
  | nil => contradiction
  | cons s ts =>
    obtain ⟨⟨hlen,hv⟩,h⟩ := (Bool.and_eq_true_iff.mp hc).imp_left Bool.and_eq_true_iff.mp
    have len := eq_of_beq hlen
    apply splits_and_nodup_of_brackets hp hd (fun j => ((s::ts).getD j.val default).real)
    intro j
    simpa only [eval_map,Fin.val_castSucc,Fin.val_succ] using
      brackets_spec sig certificate hv h j.val (len ▸ j.isLt)

private theorem walk_eq (scale : ℤ) (cs rev : List ℤ) (s : Sample) (v : ℤ) (ts : List Sample) :
    brackets scale cs rev s v ts = ModularNumbers.walk (Sample.signed scale cs rev) s v ts := by
  induction ts generalizing s v with
  | nil => rfl
  | cons t ts ih => simp only [brackets,ModularNumbers.walk,ih]

theorem splits_of_check {scale : ℤ} (hs : 0 < scale) {cs : List ℤ} {d : ℕ} {xs : List Sample}
    (hp : (ofCoeffList cs).map (Int.castRingHom ℝ) ≠ 0)
    (hd : ((ofCoeffList cs).map (Int.castRingHom ℝ)).natDegree = d) (hc : check scale cs d xs) :
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).Splits ∧
    ((ofCoeffList cs).map (Int.castRingHom ℝ)).roots.Nodup := by
  have hcs : cs ≠ [] := by intro hh; simp [hh,ofCoeffList_nil] at hp
  apply splits_of_oracle (xs := xs) (sig := Sample.signed scale cs cs.reverse) _ hp hd
  · cases xs <;> simpa only [check,ModularNumbers.checkWith,walk_eq] using hc
  · intro u hu hn
    have hsig : Sample.signed scale cs cs.reverse u = ModularNumbers.chartSign cs.length
        (fun q => sign scale q cs) (fun q => sign scale q cs.reverse) u := by cases u <;> rfl
    rw [hsig] at hn ⊢
    exact chartSign_sound (fun _ hq h => sign_sound hs hq h) (fun _ hq h => sign_sound hs hq h)
      hcs hu hn

end GLZ.Dyadic
