module

public import GLZ.BetaLowModeBounds
public import GLZ.BetaLeftHighModes
public import GLZ.BetaGeometric

/-! The pointwise low-radius majorant has only two inverse powers.
Its absolute coefficient keeps the small odd-order speed difference. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock

private theorem square_max_inverse {t : ℝ} (ht : 0 < t) :
    let p := max 1 (Real.sqrt t)⁻¹
    let q := max 1 t⁻¹
    p^2 = q ∧ q^2 ≤ 1+t^(-2:ℝ) := by
  let y := (Real.sqrt t)⁻¹
  have yp : 0 < y := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have y₂ : y^2 = t⁻¹ := by unfold y; rw [inv_pow,Real.sq_sqrt ht.le]
  have E : (max 1 y)^2 = max 1 t⁻¹ := by
    rcases le_total 1 y with h | h
    · have z : (1:ℝ) ≤ t⁻¹ := by
        rw [← y₂]
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2
      rw [max_eq_right h,max_eq_right z,y₂]
    · have z : t⁻¹ ≤ 1 := by
        rw [← y₂]
        simpa only [one_pow] using pow_le_pow_left₀ yp.le h 2
      rw [max_eq_left h,max_eq_left z,one_pow]
  refine ⟨E,?_⟩
  have e : t^(-2:ℝ) = (t⁻¹)^2 := by
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg ht.le,Real.rpow_two,inv_pow]
  rw [e]
  rcases le_total 1 t⁻¹ with h | h
  · rw [max_eq_right h]; linarith only [sq_nonneg t⁻¹]
  · rw [max_eq_left h,one_pow]; linarith only [sq_nonneg t⁻¹]

theorem norm_leftBetaLowMode_sum {N : ℕ} (hN : 400 ≤ N) {a r t ε : ℝ}
    (ha : 1 < a) (hr : 0 < r) (hc : clock a r < 0)
    (hH : -clock a r ≤ Real.log (16*(N:ℝ)))
    (ht : 0 < t) (hT : t ≤ shape N/(2*betaClockNorm (-clock a r)))
    (hε : ε = 1 ∨ ε = -1)
    (V : IntegrableOn (fun t => |normalizedBetaErrorSlope (betaParameter a r) t|) (Ioi 0))
    (V₀ : (∫ t in Ioi (0:ℝ), |normalizedBetaErrorSlope (betaParameter a r) t|) ≤ 4) :
    let H := -clock a r
    let A := if ε = -1 ∧ a ≤ 2 then a-1 else 1
    let f := leftBetaWeightedMode a r H t ε
    Summable (fun k => ‖f k‖) ∧
      ‖∑' k, f k‖ ≤ 10000*(shape N)^3*A*(1+t^(-2:ℝ)) := by
  let H := -clock a r
  let A := if ε = -1 ∧ a ≤ 2 then a-1 else 1
  let f := leftBetaWeightedMode a r H t ε
  let m := shape N
  let ρ := betaClockNorm H
  let α := leftBetaRayRate H t
  let q := Real.exp (-α)
  let y := (Real.sqrt t)⁻¹
  let P := max 1 y
  let R := max 1 t⁻¹
  let G := 1+m/t
  let M := 2+4/Real.sqrt t
  have hN' : (400:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have m₂ : 2 ≤ m := by unfold m shape; linarith only [hN']
  have m₁ : 1 ≤ m := by linarith only [m₂]
  have mp : 0 < m := zero_lt_one.trans_le m₁
  have hp : 0 < H := neg_pos.mpr hc
  have ρp : 0 < ρ := betaClockNorm_pos H
  have ρS := betaClockNorm_small hN' ⟨hp.le,hH⟩
  have Hρ : H ≤ ρ := by
    unfold ρ betaClockNorm
    exact (Real.le_sqrt hp.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg Real.pi))
  have ρU : ρ ≤ m := by
    apply (sq_le_sq₀ ρp.le mp.le).mp
    have L := le_mul_of_one_le_left mp.le m₁
    change m ≤ m*m at L
    change ρ^2 ≤ (N:ℝ)/4 at ρS
    unfold m shape at L ⊢
    linarith only [L,ρS,hN']
  have tU : t ≤ m := hT.trans (div_le_self mp.le (by
    have p : Real.pi ≤ ρ := betaClockNorm_ge_pi H
    linarith only [p,Real.pi_gt_three]))
  have αp : 0 < α := by unfold α leftBetaRayRate; positivity
  have d : α⁻¹ ≤ m/t := by
    have G : t/ρ ≤ α := by
      unfold α leftBetaRayRate
      apply div_le_div_of_nonneg_right _ ρp.le
      have p : (1:ℝ) ≤ 2*Real.pi^2 := by nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
      exact le_mul_of_one_le_left ht.le p
    have p := (inv_le_inv₀ αp (div_pos ht ρp)).mpr G
    rw [inv_div] at p
    exact p.trans (div_le_div_of_nonneg_right ρU ht.le)
  have g₁ : 1 ≤ G := le_add_of_nonneg_right (div_nonneg mp.le ht.le)
  have g₀ : 0 ≤ G := zero_le_one.trans g₁
  obtain ⟨s₀,s₁,B₀,B₁⟩ := geometric_odd_bounds αp
  have v : 1+α⁻¹ ≤ G := by unfold G; linarith only [d]
  have S₀ : (∑' k : ℕ,q^k) ≤ G := B₀.trans v
  have S₁ : (∑' k : ℕ,(2*(k:ℝ)+1)*q^k) ≤ G+2*G^2 := by
    have u : 0 ≤ 1+α⁻¹ := by positivity
    exact B₁.trans (by linarith only [v,pow_le_pow_left₀ u v 2])
  have iP : 1 ≤ P := le_max_left _ _
  have iR : 1 ≤ R := le_max_left _ _
  have rT : t⁻¹ ≤ R := le_max_right _ _
  have pR : P^2 = R := (square_max_inverse ht).1
  have r₂ : R^2 ≤ 1+t^(-2:ℝ) := (square_max_inverse ht).2
  have pR₀ : P ≤ R := by rw [← pR,pow_two]; exact le_mul_of_one_le_left (zero_le_one.trans iP) iP
  have MY : M ≤ 6*P := by
    have h : y ≤ P := le_max_right 1 y
    unfold M
    rw [div_eq_mul_inv]
    change 2+4*y ≤ 6*P
    linarith only [h,iP]
  have rp : t^(-1/2:ℝ) = y := by
    unfold y
    rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg ht.le,Real.sqrt_eq_rpow]
  have phase (k : ℕ) : Real.exp (-α*(k:ℝ)) = q^k := by
    rw [mul_comm,Real.exp_nat_mul]
  have tail (J : ℝ) (hJ : J ≤ 1800*m^2*R^2) :
      J ≤ 10000*m^3*(1+t^(-2:ℝ)) := by
    have u : m^2 ≤ m^3 := by
      simpa only [pow_succ m 2] using le_mul_of_one_le_right (sq_nonneg m) m₁
    calc
      _ ≤ 1800*m^2*R^2 := hJ
      _ ≤ 10000*m^3*R^2 := mul_le_mul_of_nonneg_right (by linarith only [u,sq_nonneg m]) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left r₂ (by positivity)
  change Summable (fun k => ‖f k‖) ∧ ‖∑' k, f k‖ ≤ 10000*m^3*A*(1+t^(-2:ℝ))
  by_cases hA : ε = -1 ∧ a ≤ 2
  · let B := 2+6*t*(H+2)
    let C := 6*t*Real.pi
    have A₀ : 0 ≤ A := by unfold A; rw [if_pos hA]; linarith only [ha]
    have Mp : 0 ≤ M := by unfold M; positivity
    have bp : 0 ≤ B := by unfold B; positivity
    have cp : 0 ≤ C := by unfold C; positivity
    have ds (k : ℕ) : ‖f k‖ ≤ (A*M)*(B*q^k+C*((2*(k:ℝ)+1)*q^k)) := by
      have b := norm_leftBetaMode_low_le ha hr hc ht hε V V₀ k
      change ‖leftBetaMode a r H t ε k‖ ≤ M*
        (if ε = -1 ∧ a ≤ 2 then (a-1)*(2+6*t*(H+2+(2*(k:ℝ)+1)*Real.pi))
         else 36*max 1 (t^(-1/2:ℝ))) at b
      rw [if_pos hA] at b
      unfold f
      rw [norm_leftBetaWeightedMode,phase]
      refine (mul_le_mul_of_nonneg_left b (pow_nonneg (Real.exp_pos _).le _)).trans_eq ?_
      unfold A M B C
      rw [if_pos hA]
      ring
    have sm := (((s₀.mul_left B).add (s₁.mul_left C)).mul_left (A*M))
    have ss : Summable (fun k => ‖f k‖) :=
      sm.of_norm_bounded (fun k => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ds k)
    have P₀ : ‖∑' k, f k‖ ≤ (A*M)*(B*G+C*(G+2*G^2)) := by
      refine (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum ds sm).trans ?_)
      rw [tsum_mul_left,((s₀.mul_left B).tsum_add (s₁.mul_left C)),tsum_mul_left,tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left S₀ bp) (mul_le_mul_of_nonneg_left S₁ cp))
        (mul_nonneg A₀ Mp)
    have Bu : B ≤ 2+12*m*t := by
      have h : H+2 ≤ 2*m := by linarith only [Hρ,ρU,m₂]
      unfold B
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*t)]
    have Cu : C ≤ 24*t := by
      unfold C
      linarith only [mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by positivity : 0 ≤ 6*t)]
    have h : B*G+C*(G+2*G^2) ≤ 300*m^2*R := by
      refine (add_le_add (mul_le_mul_of_nonneg_right Bu g₀)
        (mul_le_mul_of_nonneg_right Cu (by positivity))).trans ?_
      have e : (2+12*m*t)*G+24*t*(G+2*G^2) =
          2+2*m*t⁻¹+12*m*t+12*m^2+72*t+120*m+48*m^2*t⁻¹ := by
        unfold G
        field_simp [ht.ne'] <;> ring
      rw [e]
      have mr : m ≤ m^2 := by rw [pow_two]; exact le_mul_of_one_le_left mp.le m₁
      have r : m^2 ≤ m^2*R := le_mul_of_one_le_right (sq_nonneg _) iR
      have tt : m*t ≤ m^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left tU mp.le
      have Rm : m*t⁻¹ ≤ m^2*R := (mul_le_mul_of_nonneg_left rT mp.le).trans
        (mul_le_mul_of_nonneg_right mr (zero_le_one.trans iR))
      have Rm₂ := mul_le_mul_of_nonneg_left rT (sq_nonneg m)
      linarith only [mr,r,tt,Rm,Rm₂,tU,m₁]
    have M₀ : M ≤ 6*R := MY.trans (mul_le_mul_of_nonneg_left pR₀ (by norm_num))
    have b : M*(B*G+C*(G+2*G^2)) ≤ 1800*m^2*R^2 := by
      exact ((mul_le_mul_of_nonneg_left h Mp).trans
        (mul_le_mul_of_nonneg_right M₀ (by positivity))).trans_eq (by ring)
    refine ⟨ss,P₀.trans ?_⟩
    have tBound := mul_le_mul_of_nonneg_left (tail _ b) A₀
    convert tBound using 1 <;> ring
  · have ae : A = 1 := by unfold A; exact if_neg hA
    have ds (k : ℕ) : ‖f k‖ ≤ (216*R)*q^k := by
      have b := norm_leftBetaMode_low_le ha hr hc ht hε V V₀ k
      change ‖leftBetaMode a r H t ε k‖ ≤ M*
        (if ε = -1 ∧ a ≤ 2 then (a-1)*(2+6*t*(H+2+(2*(k:ℝ)+1)*Real.pi))
         else 36*max 1 (t^(-1/2:ℝ))) at b
      rw [if_neg hA,rp] at b
      unfold f
      rw [norm_leftBetaWeightedMode,phase]
      have β : ‖leftBetaMode a r H t ε k‖ ≤ 216*R :=
        (b.trans (mul_le_mul_of_nonneg_right MY (by positivity : 0 ≤ 36*P))).trans_eq (by
          rw [← pR]
          ring)
      exact (mul_le_mul_of_nonneg_left β (pow_nonneg (Real.exp_pos _).le _)).trans_eq (by ring)
    have sm := s₀.mul_left (216*R)
    have ss : Summable (fun k => ‖f k‖) :=
      sm.of_norm_bounded (fun k => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ds k)
    have P₀ : ‖∑' k, f k‖ ≤ (216*R)*G := by
      refine (norm_tsum_le_tsum_norm ss).trans ((ss.tsum_le_tsum ds sm).trans ?_)
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left S₀ (by positivity)
    have U : G ≤ 2*m*R := by
      unfold G
      have a : 1 ≤ m*R := iR.trans (le_mul_of_one_le_left (zero_le_one.trans iR) m₁)
      have b := mul_le_mul_of_nonneg_left rT mp.le
      rw [← div_eq_mul_inv] at b
      linarith only [a,b]
    have p : (216*R)*G ≤ 1800*m^2*R^2 := by
      apply (mul_le_mul_of_nonneg_left U (by positivity : 0 ≤ 216*R)).trans
      have u : m ≤ m^2 := by rw [pow_two]; exact le_mul_of_one_le_left mp.le m₁
      have q := mul_le_mul_of_nonneg_right u (sq_nonneg R)
      linarith only [q, mul_nonneg (sq_nonneg m) (sq_nonneg R)]
    refine ⟨ss,P₀.trans (tail _ p) |>.trans_eq ?_⟩
    rw [ae,mul_one]

end GLZ.WaveNodes
