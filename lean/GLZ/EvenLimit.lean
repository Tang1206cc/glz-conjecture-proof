module

public import GLZ.SmallParameter
public import GLZ.LargeParameter

/-! After rescaling the even transfer pair by the reciprocal parameter, its
limit is an iteration of two Euler derivatives. Weighted Rolle gives every
negative root at large positive parameter in these orders. -/

@[expose] public section

namespace GLZ.EvenLimit

open Polynomial Set
open scoped Topology

private noncomputable def L (p : (ℝ[X])[X]) : (ℝ[X])[X] := X*(X-1)*p.derivative

private noncomputable def pair : ℕ → (ℝ[X])[X] × (ℝ[X])[X]
  | 0 => (X,X)
  | d+1 =>
    let a := (pair d).1
    let b := (pair d).2
    let u := X*L b
    let v := C X*u+L a
    let next := X*L v
    (next,next+L u)

private noncomputable def atParam (t : ℝ) (p : (ℝ[X])[X]) : ℝ[X] := p.map (evalRingHom t)

private theorem mapL (t : ℝ) (p : (ℝ[X])[X]) : atParam t (L p) = mobiusEuler (atParam t p) := by
  simp [atParam,L,mobiusEuler,derivative_map]

private theorem derivScalar (t : ℝ) (p : ℝ[X]) :
    mobiusEuler (C t*p) = C t*mobiusEuler p := by
  simp [mobiusEuler]
  ring

private theorem scalar (t c : ℝ) (ht : t*c=1) (q : ℝ) (f g : ℝ[X]) :
    C t*(C q*f)+C q*g = C (t*q)*(f+C c*g) := by
  have eq : (C t : ℝ[X])*C c=1 := by rw [← map_mul,ht,map_one]
  rw [map_mul]
  linear_combination -(C q*g)*eq

private theorem specialized (t c : ℝ) (ht : t*c=1) (d : ℕ) :
    atParam t (pair d).1 = C (t^d)*(mobiusPair c (2*d)).1 ∧
    atParam t (pair d).2 = C (t^d)*(mobiusPair c (2*d)).2 := by
  induction d with
  | zero => simp [pair,atParam,mobiusPair]
  | succ d ih =>
    let f := (mobiusPair c (2*d)).1
    let g := (mobiusPair c (2*d)).2
    let u := X*mobiusEuler g
    let v := u+C c*mobiusEuler f
    have E (p : (ℝ[X])[X]) : atParam t (X*L p) = X*mobiusEuler (atParam t p) := by
      change (X*L p).map _ = _
      rw [Polynomial.map_mul,map_X]
      exact congrArg (X*·) (mapL t p)
    have A : atParam t (X*L (pair d).2) = C (t^d)*u := by
      rw [E,ih.2,derivScalar]
      dsimp only [u,g]
      ring
    have B : atParam t (C X*(X*L (pair d).2)+L (pair d).1) = C (t^(d+1))*v := by
      change (_+_ : (ℝ[X])[X]).map _ = _
      rw [Polynomial.map_add,Polynomial.map_mul,map_C,coe_evalRingHom,eval_X]
      change C t*atParam t (X*L (pair d).2) + atParam t (L (pair d).1) = _
      rw [A,mapL,ih.1,derivScalar,pow_succ']
      exact scalar t c ht (t^d) u (mobiusEuler f)
    have F : atParam t (X*L (C X*(X*L (pair d).2)+L (pair d).1)) = C (t^(d+1))*(X*mobiusEuler v) := by
      rw [E,B,derivScalar]
      ring
    rw [show 2*(d+1) = 2*d+1+1 by omega]
    refine ⟨F,?_⟩
    change (_+_ : (ℝ[X])[X]).map _ = C (t^(d+1))*(X*mobiusEuler v+C c*mobiusEuler u)
    rw [Polynomial.map_add]
    change atParam t (X*L (C X*(X*L (pair d).2)+L (pair d).1)) + atParam t (L (X*L (pair d).2)) = _
    rw [F,mapL,A,derivScalar,pow_succ']
    have eq : (C t : ℝ[X])*C c=1 := by rw [← map_mul,ht,map_one]
    rw [map_mul]
    linear_combination -(C (t^d)*mobiusEuler u)*eq

private theorem at_zero (d : ℕ) :
    atParam 0 (pair (d+1)).1 = X*mobiusEuler (mobiusEuler (atParam 0 (pair d).1)) := by
  change (X*L (C X*(X*L (pair d).2)+L (pair d).1)).map _ = _
  rw [Polynomial.map_mul,map_X]
  change X*atParam 0 (L _) = _
  rw [mapL]
  congr 2
  change (_+_ : (ℝ[X])[X]).map _ = _
  rw [Polynomial.map_add,Polynomial.map_mul,map_C,coe_evalRingHom,eval_X]
  change C (0:ℝ)*_+atParam 0 (L (pair d).1) = _
  rw [map_zero,zero_mul,zero_add,mapL]

private theorem unscale_X {p : ℝ[X]} {n : ℕ} (h : Oscillates (X*p) n) : Oscillates p n := by
  obtain ⟨r,ins,inc,s⟩ := h
  refine ⟨r,ins,inc,?_⟩
  intro j hj
  have h := s j hj
  rw [eval_mul,eval_X,mul_left_comm] at h
  exact pos_of_mul_pos_right h (ins j hj).1.le

private theorem oscillates {d : ℕ} (hd : 0 < d) : Oscillates (atParam 0 (pair d).1) (2*d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [at_zero]
    cases d with
    | zero =>
      have z : atParam 0 (pair 0).1 = X := by simp [atParam,pair]
      rw [z]
      apply oscillates_step (by decide : 0 < 1) _ (by simp [mobiusEuler]) (by simp [mobiusEuler])
      refine ⟨fun _ => 1/2,by intro j hj; norm_num,by omega,?_⟩
      intro j hj
      obtain rfl : j=0 := by omega
      norm_num [mobiusEuler]
    | succ k =>
      have pos : 0 < 2*(k+1) := by omega
      have zero (v : ℝ) (hv : v=0 ∨ v=1) : (atParam 0 (pair (k+1)).1).eval v = 0 := by
        rw [at_zero]
        rcases hv with rfl | rfl <;> simp [mobiusEuler]
      have first := unscale_X (oscillates_step pos (ih (by omega)) (zero _ (Or.inl rfl)) (zero _ (Or.inr rfl)))
      rw [show 2*(k+1+1) = (2*(k+1)+1)+1 by omega]
      exact oscillates_step (by omega) first (by simp [mobiusEuler]) (by simp [mobiusEuler])

private theorem eval_continuous (p : (ℝ[X])[X]) (x : ℝ) :
    Continuous fun t : ℝ => (atParam t p).eval x := by
  simp only [atParam,eval_map,eval₂_eq_sum_range,coe_evalRingHom]
  fun_prop

private theorem roots_from_oscillation {n : ℕ} (hn : 0 < n) {c : ℝ}
    (H : Oscillates (mobiusPair c n).1 n) :
    ∃ root : Fin (n-1) → ℝ, Function.Injective root ∧
      ∀ j, root j < 0 ∧ (pencil n c).eval (root j) = 0 := by
  obtain ⟨s,ins,inc,signs⟩ := H
  let pts (j : Fin (n-1+1)) := s j.val
  have br (j : Fin (n-1)) : pts j.castSucc < pts j.succ ∧
      (mobiusPair c n).1.eval (pts j.castSucc)*(mobiusPair c n).1.eval (pts j.succ) < 0 := by
    have hj := j.isLt
    refine ⟨inc j.val (by omega),?_⟩
    have a := mul_pos (signs j.val (by omega)) (signs (j.val+1) (by omega))
    rw [mul_mul_mul_comm,← pow_add] at a
    have odd : Odd (n+j.val+(n+(j.val+1))) := ⟨n+j.val,by omega⟩
    rw [odd.neg_one_pow,neg_one_mul,neg_pos] at a
    exact a
  obtain ⟨r,mono,inside⟩ := roots_in_brackets pts br
  have mem (j : Fin (n-1)) : r j ∈ Ioo (0:ℝ) 1 :=
    ⟨(ins j.val (by have := j.isLt; omega)).1.trans (inside j).1.1,
      (inside j).1.2.trans (ins (j.val+1) (by have := j.isLt; omega)).2⟩
  let x (j : Fin (n-1)) := 1-1/r j
  have xn (j : Fin (n-1)) : x j < 0 :=
    sub_neg.mpr ((one_lt_div (mem j).1).mpr (by simpa using (mem j).2))
  have xm : StrictMono x := fun i j hij =>
    sub_lt_sub_left (one_div_lt_one_div_of_lt (mem i).1 (mono hij)) 1
  refine ⟨x,xm.injective,fun j => ⟨xn j,?_⟩⟩
  have E := mobiusPair_eval hn c (x j) (r j) (by
    dsimp [x]; rw [sub_sub_cancel,div_mul_cancel₀ _ (mem j).1.ne'])
  simp only [coe_aeval_eq_eval,(inside j).2,mul_zero] at E
  exact (mul_eq_zero.mp E).resolve_left (xn j).ne

/-- All 2d-1 negative roots at sufficiently large positive c, for even order. -/
theorem negative_roots_eventually {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C < c →
      ∃ root : Fin (2*d-1) → ℝ, Function.Injective root ∧
        ∀ j, root j < 0 ∧ (pencil (2*d) c).eval (root j) = 0 := by
  obtain ⟨s,ins,inc,signs⟩ := oscillates hd
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ j : Fin (2*d),
      0 < (-1:ℝ)^(2*d+j.val)*(atParam t (pair d).1).eval (s j.val) := by
    apply Filter.eventually_all.mpr
    intro j
    have ct : Continuous fun t : ℝ => (-1:ℝ)^(2*d+j.val)*(atParam t (pair d).1).eval (s j.val) :=
      continuous_const.mul (eval_continuous _ _)
    exact ct.continuousAt.tendsto.eventually (eventually_gt_nhds (signs _ j.isLt))
  obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨1/ε,one_div_pos.mpr hε,?_⟩
  intro c hc
  have cp := (one_div_pos.mpr hε).trans hc
  have tp := one_div_pos.mpr cp
  have ht : 1/c < ε := (one_div_lt cp hε).mpr hc
  have all := ball (show 1/c ∈ Metric.ball (0:ℝ) ε by simpa [Real.dist_eq,abs_of_pos cp] using ht)
  apply roots_from_oscillation (by omega)
  refine ⟨s,ins,inc,?_⟩
  intro j hj
  have a := all ⟨j,hj⟩
  dsimp only at a
  rw [(specialized (1/c) c (one_div_mul_cancel cp.ne') d).1,eval_mul,eval_C,mul_left_comm] at a
  exact pos_of_mul_pos_right a (pow_pos tp _).le

/-- In every positive even order all roots of sufficiently large positive
spectral lines are real, with the full counts on each side. -/
theorem splits_eventually {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, C < c → (pencil (2*d) c).Splits := by
  obtain ⟨a,ap,A⟩ := negative_roots_eventually hd
  obtain ⟨b,_,B⟩ := pencil_roots_beyond_turn_eventually (show 0 < 2*d by omega)
  refine ⟨max a b,ap.trans_le (le_max_left ..),?_⟩
  intro c hc
  have cp := ap.trans ((le_max_left _ _).trans_lt hc)
  obtain ⟨n,ni,nz⟩ := A c ((le_max_left _ _).trans_lt hc)
  obtain ⟨p,pi,pz⟩ := B c ((le_max_right _ _).trans_lt hc)
  exact pencil_splits_of_counts (by omega) cp n p ni pi nz
    (fun i => ⟨(show (0:ℝ)<1+1/(4*c) by positivity).trans (pz i).1,(pz i).2⟩)

end GLZ.EvenLimit
