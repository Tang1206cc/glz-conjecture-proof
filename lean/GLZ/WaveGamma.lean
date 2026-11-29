module

public import GLZ.WaveSeries
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-! Gamma and hypergeometric formulas for the two residue amplitudes. The
interpolation is matched to the absolutely convergent series of the pencil. -/

@[expose] public section

namespace GLZ.WaveNodes

open Finset Complex

private theorem other_product {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (∏ k ∈ range n, (1+((k:ℝ)+1)/x)⁻¹)*Real.Gamma (1+x+n) =
      x^n*Real.Gamma (1+x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (0:ℝ) < 1+x+n := by positivity
    have factor : (1+((n:ℝ)+1)/x)⁻¹*(1+x+n) = x := by
      have e : 1+((n:ℝ)+1)/x = (1+x+n)/x := by field_simp; ring
      rw [e, inv_div, div_mul_cancel₀ _ hp.ne']
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hp.ne', pow_succ]
    calc
      _ = ((∏ k ∈ range n, (1+((k:ℝ)+1)/x)⁻¹)*Real.Gamma (1+x+n))*
            ((1+((n:ℝ)+1)/x)⁻¹*(1+x+n)) := by ring
      _ = _ := by rw [ih, factor]; ring

theorem beta_gamma {b : ℝ} (hb : 0 < b) (j : ℕ) :
    let q : ℝ := (j:ℝ)+1
    beta b j = (b*q^2)^(j+1)*Real.Gamma (1+b*q) /
      (((j+1).factorial:ℝ)*Real.Gamma (1+(b+1)*q)) := by
  let q : ℝ := (j:ℝ)+1
  have hq : 0 < q := by dsimp [q]; positivity
  have e : 1+(b+1)*q = 1+b*q+((j+1:ℕ):ℝ) := by push_cast; dsimp [q]; ring
  have hg : 0 < Real.Gamma (1+(b+1)*q) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  have H := other_product (mul_pos hb hq) (j+1)
  change (∏ k ∈ range (j+1), other b j k)*Real.Gamma (1+b*q+((j+1:ℕ):ℝ)) = _ at H
  change _ = (b*q^2)^(j+1)*Real.Gamma (1+b*q) /
    (((j+1).factorial:ℝ)*Real.Gamma (1+(b+1)*q))
  apply (eq_div_iff (mul_ne_zero (by positivity) hg.ne')).mpr
  rw [beta, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  change q^j/(j.factorial:ℝ)*(∏ k ∈ range (j+1), other b j k)*
    ((q*(j.factorial:ℝ))*Real.Gamma (1+(b+1)*q)) = _
  rw [e]
  calc
    _ = (q^j*q)*((∏ k ∈ range (j+1), other b j k)*
          Real.Gamma (1+b*q+((j+1:ℕ):ℝ))) := by field_simp
    _ = _ := by rw [H, ← pow_succ, ← mul_assoc, ← mul_pow]; ring

private theorem gamma_mul_gamma {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    let q : ℝ := (j:ℝ)+1
    gamma b j k*((k.factorial:ℝ)*Real.Gamma (1+(b+1)*q+k)) =
      (b*q^2)^k*Real.Gamma (1+(b+1)*q) := by
  let q : ℝ := (j:ℝ)+1
  let u := 1+(b+1)*q
  have hp : 0 < u := by dsimp [u,q]; positivity
  change gamma b j k*((k.factorial:ℝ)*Real.Gamma (u+k)) = (b*q^2)^k*Real.Gamma u
  induction k with
  | zero => simp [gamma]
  | succ k ih =>
    have h : 0 < u+k := by positivity
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h.ne']
    rw [gamma, show (b+1)*((j:ℝ)+1)+k+1 = u+k by dsimp [u,q]; ring]
    change gamma b j k*(b*q^2/(((k:ℝ)+1)*(u+k)))*
      ((((k:ℝ)+1)*(k.factorial:ℝ))*((u+k)*Real.Gamma (u+k))) = _
    calc
      _ = (gamma b j k*((k.factorial:ℝ)*Real.Gamma (u+k)))*(b*q^2) := by
        field_simp
      _ = _ := by rw [ih, pow_succ]; ring

theorem gamma_gamma {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    let q : ℝ := (j:ℝ)+1
    gamma b j k = (b*q^2)^k*Real.Gamma (1+(b+1)*q) /
      ((k.factorial:ℝ)*Real.Gamma (1+(b+1)*q+k)) := by
  apply (eq_div_iff _).mpr (gamma_mul_gamma hb j k)
  exact mul_ne_zero (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne'

/-- Regularized `₀F₁`, with the Gamma factor in every coefficient. -/
theorem regularized_zero_one_eq (u z : ℂ) :
    regularizedHGFun 0 ({u} : Multiset ℂ) z =
      ∑' k : ℕ, z^k/((k.factorial:ℂ)*Gamma (u+k)) := by
  rw [regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum]
  apply tsum_congr
  intro k
  simp [regularizedHGFunCoeff, div_eq_mul_inv, mul_comm]

noncomputable def interpolatedAmplitude (b r : ℝ) (s : ℂ) : ℂ :=
  ((b*r:ℝ):ℂ)^s * s^(2*s) * (Gamma (1+(b:ℂ)*s)/Gamma (1+s)) *
    regularizedHGFun 0 ({1+((b:ℂ)+1)*s} : Multiset ℂ) ((b*r:ℝ)*s^2)

private theorem amplitude_term {b r : ℝ} (hb : 0 < b) (j k : ℕ) :
    let q : ℂ := ((j+1:ℕ):ℂ)
    ((beta b j*r^(j+1)*(gamma b j k*r^k):ℝ):ℂ) =
      (((b*r:ℝ):ℂ)^q*q^(2*q)*(Gamma (1+(b:ℂ)*q)/Gamma (1+q))) *
        (((b*r:ℝ)*q^2)^k/((k.factorial:ℂ)*Gamma (1+((b:ℂ)+1)*q+k))) := by
  rw [beta_gamma hb, gamma_gamma hb]
  dsimp only
  let q : ℂ := ((j+1:ℕ):ℂ)
  have hg : Gamma (1+((b:ℂ)+1)*q) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by dsimp [q]; simp [mul_re]; positivity)
  have hk : Gamma (1+((b:ℂ)+1)*q+k) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by dsimp [q]; simp [mul_re]; positivity)
  rw [show 2*q = ((2*(j+1):ℕ):ℂ) by simp [q]]
  change _ = ((b*r:ℝ):ℂ)^((j+1:ℕ):ℂ) * q^((2*(j+1):ℕ):ℂ) * _ * _
  rw [cpow_natCast, cpow_natCast, add_comm 1 q, Gamma_nat_eq_factorial]
  simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast, ← Complex.Gamma_ofReal,
    ofReal_add, ofReal_one, Nat.cast_add, Nat.cast_one]
  rw [show (j:ℂ)+1 = q by simp [q]]
  have hfac (n : ℕ) : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [pow_mul q 2]
  generalize Gamma (1+((b:ℂ)+1)*q+k) = v at hk ⊢
  generalize Gamma (1+((b:ℂ)+1)*q) = u at hg ⊢
  field_simp [hg, hk, hfac]
  simp only [mul_pow]
  ring

/-- At the positive integers the interpolation gives the sum over offsets
of the original residue, including its factor `r^(j+1)`. -/
theorem amplitude_nat {b r : ℝ} (hb : 0 < b) (j : ℕ) :
    interpolatedAmplitude b r ((j+1:ℕ):ℂ) =
      ∑' k : ℕ, ((beta b j*r^(j+1)*(gamma b j k*r^k):ℝ):ℂ) := by
  rw [interpolatedAmplitude, regularized_zero_one_eq, ← tsum_mul_left]
  exact tsum_congr fun k => (amplitude_term (r := r) hb j k).symm

end GLZ.WaveNodes
