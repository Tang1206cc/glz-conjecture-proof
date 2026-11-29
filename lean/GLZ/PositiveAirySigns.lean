module

public import GLZ.AiryTurningMoment
public import GLZ.AiryReflectionMoment
public import GLZ.PositiveExteriorProjection

/-! The exact contour projection and the two normalized error bounds
give the four alternating signs near the positive turning point. -/

@[expose] public section

namespace GLZ.PositivePhase

open Set GLZ.AirySeries GLZ.GammaExpectation GLZ.ExteriorGamma

private theorem coordinate_lower (i : Fin 4) : (13/4:ℝ) ≤ coordinate i := by
  fin_cases i <;> norm_num [coordinate,coordinateQ]

private theorem signed_airy_contour {A B b β : ℝ} {N : ℕ}
    (hB : 0 < B) (hAB : B < A) (hb : 0 < b) (hN : 400 ≤ N)
    (hν : reflectionNu A B b < 1)
    (hcos : reflectionNu A B b = Real.cos β) (hβ : β ∈ Icc (0:ℝ) (Real.pi/2))
    (i : Fin 4) (hW : reflectionClock A B b ≤ 2)
    (hWτ : reflectionClock A B b ≤ 614/1000+2*(1-reflectionNu A B b))
    (hc : (2*(1-reflectionNu A B b))^3*((N:ℝ)+1)^2 =
      (coordinate i)^3*(reflectionClock A B b)^2) :
    0 < (-1:ℝ)^(i.val+1)*(brokenContourMoment A B b N 1).im := by
  let ν := reflectionNu A B b
  let W := reflectionClock A B b
  let m := (N:ℝ)+1
  let μ := coordinate i
  let γ := airyScale W m
  let C := turningNormalization A B b N γ
  let P := unitAverage m (airyUnitAmplitude (A*b) (B*b) (m/W))
  let q : ℝ := (-1:ℝ)^(i.val+1)
  have μL : 13/4 ≤ μ := coordinate_lower i
  have μp : 0 < μ := by linarith only [μL]
  have μU : μ ≤ 1843/250 := coordinate_le_last_value i
  have Wp : 0 < W := reflectionClock_pos hB hAB hb hν.le
  have mL : 401 ≤ m := by
    have n : (400:ℝ) ≤ N := by exact_mod_cast hN
    unfold m
    linarith only [n]
  have mp : 0 < m := by linarith only [mL]
  obtain ⟨ν₀,WU,gp,gU,bU,sL,sU,ratio⟩ :=
    airyProbeParameters mL Wp hW hWτ μp μU hν hcos.symm hβ hc
  have Qν : ν ∈ Ico (9/10:ℝ) 1 := ⟨(by norm_num : (9/10:ℝ) ≤ 1887/2000).trans ν₀.le,hν⟩
  have gC : γ^3 = W/m := airyScale_cube Wp mp
  have tt : 0 < 2*(1-ν) := by linarith only [hν]
  have τ : 2*(1-ν) = μ*γ^2 := by
    apply (pow_left_inj₀ tt.le (by positivity : 0 ≤ μ*γ^2) (by decide : (3:ℕ) ≠ 0)).mp
    calc
      (2*(1-ν))^3 = μ^3*(W/m)^2 := by
        rw [div_pow,← mul_div_assoc]
        exact (eq_div_iff (pow_ne_zero _ mp.ne')).mpr hc
      _ = _ := by rw [← gC]; ring
  have lo : (9/5:ℝ) ≤ Real.sqrt μ := (Real.le_sqrt (by norm_num) μp.le).mpr
    ((by norm_num : (9/5:ℝ)^2 ≤ 13/4).trans μL)
  have up : Real.sqrt μ ≤ 68/25 := (Real.sqrt_le_left (by norm_num)).mpr (μU.trans (by norm_num))
  have Bγ : β/γ ∈ Icc (9/5:ℝ) (137/50) := ⟨lo.trans sL,sU.trans
    ((mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 201/200)).trans (by norm_num))⟩
  have AE := airy_main_branch_error_le hB hAB hb hN Qν hcos hβ bU.le gp gU Bγ gC
    ⟨by linarith only [μL],μU⟩ τ
  change |(brokenBranchMoment A B b 0 N 1).im-C*P*airyValue μ| ≤ (299/1000)*C at AE
  have L := airy_reflected_branch_le hB hAB hb hN Qν WU gp
    (gU.trans (by norm_num)) gC ratio
  have R : ‖brokenBranchMoment A B b (reflectionShift A b) N 1‖ ≤ (1/1000)*C :=
    L.trans_eq (by unfold C turningNormalization; ring)
  have R₀ := (Complex.abs_im_le_norm _).trans R
  have E : |(brokenContourMoment A B b N 1).im-C*P*airyValue μ| ≤ (3/10)*C := by
    rw [brokenContourMoment_eq_branches hB hAB hb hν (by omega : 2 ≤ N),Complex.sub_im]
    rw [sub_right_comm]
    calc
      _ ≤ (299/1000)*C+(1/1000)*C := by
        have T := abs_add_le ((brokenBranchMoment A B b 0 N 1).im-C*P*airyValue μ)
          (-(brokenBranchMoment A B b (reflectionShift A b) N 1).im)
        rw [← sub_eq_add_neg,abs_neg] at T
        exact T.trans (add_le_add AE R₀)
      _ = (3/10)*C := by ring
  have Cp : 0 < C := by
    unfold C turningNormalization
    exact mul_pos (radialMass_pos N Wp)
      (mul_pos (by unfold gammaWeight; positivity) (mul_pos Real.pi_pos gp))
  have P₀ : 24/25 ≤ P := (airyUnitAmplitude_average (mul_pos hB hb)
    (mul_le_mul_of_nonneg_right hAB.le hb.le) (div_pos mp Wp) mL).2
  have qA : (337/1000:ℝ) < q*airyValue μ := airyValue_signed_probe_lower i
  have hL : (3/10)*C < q*(C*P*airyValue μ) := by
    have J : (3/10:ℝ) < P*(q*airyValue μ) := ((by norm_num :
      (3/10:ℝ) < (24/25)*(337/1000))).trans_le
      (mul_le_mul P₀ qA.le (by norm_num) (by linarith only [P₀]))
    calc
      _ < C*(P*(q*airyValue μ)) := by
        simpa only [mul_comm C (3/10:ℝ)] using mul_lt_mul_of_pos_left J Cp
      _ = q*(C*P*airyValue μ) := by ring
  have qa : |q| = 1 := by unfold q; rw [abs_pow,abs_neg,abs_one,one_pow]
  have e := (abs_le.mp (show |q*((brokenContourMoment A B b N 1).im-C*P*airyValue μ)| ≤
    (3/10)*C by rw [abs_mul,qa,one_mul]; exact E)).1
  change 0 < q*(brokenContourMoment A B b N 1).im
  rw [mul_sub] at e
  linarith only [e,hL]

theorem positive_airy_probe_sign {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c)
    (i : Fin 4) :
    let s := sigma c
    let A := turnIntegral s
    0 < (-1:ℝ)^(i.val+1)*(pencil N c).eval
      (physical c (airyAngle A s (N+1) ((coordinate i)^3))) := by
  obtain ⟨a,ha,rfl⟩ := spectral_parameter_exists hc
  let c := a/(a-1)^2
  let s := sigma c
  let T := turnIntegral s
  let A := a-1
  let B := 1-a⁻¹
  let m := (N:ℝ)+1
  let x := coordinate i
  let β := airyAngle T s m (x^3)
  let v := Real.cos β
  let b := exteriorScale A B v
  have hs : s ∈ Ioo (0:ℝ) 1 := sigma_mem hc
  have Tp : 0 < T := turnIntegral_pos hs
  have mp : 0 < m := by unfold m; positivity
  have xp : 0 < x := by linarith only [coordinate_lower i]
  obtain ⟨βp,hx⟩ : β ∈ Ioo (0:ℝ) (Real.pi/2) ∧ airyCube T s m v = x^3 :=
    airyAngle_spec Tp hs.1.le mp (pow_pos xp _)
  have vp : v ∈ Ioo (0:ℝ) 1 := by
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith only [βp.1,Real.pi_pos],βp.2⟩,?_⟩
    have H := Real.strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show β ∈ Icc 0 Real.pi from ⟨βp.1.le,by linarith only [βp.2,Real.pi_pos]⟩) βp.1
    simpa only [Real.cos_zero] using H
  obtain ⟨bp,eqphysical⟩ : 0 < b ∧ physical c β = c/b^2 := physical_eq_exterior ha βp
  obtain ⟨Bp,BA⟩ : 0 < B ∧ B < A := reflection_parameters_ordered ha
  have Ap := Bp.trans BA
  have nv : reflectionNu A B b = v := reflectionNu_exteriorScale (add_pos Ap Bp).ne' v
  have sE : spectralContrast A B = s := (sigma_eq_spectralContrast ha).symm
  have W : reflectionClock A B b = width T s v := by
    rw [reflectionClock_eq_width Ap Bp bp, sE, nv, ← turnIntegral_eq_turnWidth hs]
  have Wp : 0 < width T s v := width_pos Tp hs.1.le ⟨vp.1,vp.2.le⟩
  obtain ⟨W₀,W₁⟩ := width_upper_bounds Tp.le (turnIntegral_le_614 hs) ⟨hs.1.le,hs.2.le⟩
    ⟨vp.1,vp.2.le⟩
  have eq : (2*(1-reflectionNu A B b))^3*m^2 = x^3*(reflectionClock A B b)^2 := by
    rw [W,nv]
    unfold airyCube at hx
    have J := (div_eq_iff (pow_ne_zero 2 Wp.ne')).mp hx
    linear_combination J
  have nU : reflectionNu A B b < 1 := by rw [nv]; exact vp.2
  have S := signed_airy_contour Bp BA bp hN nU nv ⟨βp.1.le,βp.2.le⟩ i
    (by rwa [W]) (by rwa [W,nv]) eq
  have H := pencil_eq_broken_projection ha bp nU (N/2) (e := N%2) (by omega) (by omega)
  rw [show 2*(N/2)+N%2 = N by omega] at H
  have one : 1 < turn c := by unfold turn; exact lt_add_of_pos_right 1 (by positivity : 0 < 1/(4*c))
  have bx : 1 < c/b^2 := one.trans (exterior_point_beyond_turn ha bp nU)
  let D := (b^2/c)^2*(c/b^2-1)^(2*N+1)
  have Dp : 0 < D := mul_pos (pow_pos (div_pos (pow_pos bp _) hc) _)
    (pow_pos (sub_pos.mpr bx) _)
  change (pencil N c).eval (c/b^2)/D =
    b^N*reflectionConstant A B b*(brokenContourMoment A B b N 1).im at H
  have E := (div_eq_iff Dp.ne').mp H
  change 0 < (-1:ℝ)^(i.val+1)*(pencil N c).eval (physical c β)
  rw [eqphysical,E]
  have sign : 0 < (b^N*reflectionConstant A B b*D)*
      ((-1:ℝ)^(i.val+1)*(brokenContourMoment A B b N 1).im) :=
    mul_pos (mul_pos (mul_pos (pow_pos bp _) (reflectionConstant_pos Ap Bp bp)) Dp) S
  convert sign using 1
  ring

end GLZ.PositivePhase
