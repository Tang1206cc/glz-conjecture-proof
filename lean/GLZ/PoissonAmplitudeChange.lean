module

public import GLZ.WaveParameterChange

/-! The Gamma average varies uniformly with the logarithm of the wave
parameter. An integral bound on pointwise differences suffices. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory GLZ.NegativeClock GLZ.GammaExpectation

private theorem log_factor_norm {b : ℝ} (hb : 1/2 ≤ b) {q : ℂ} (hq : 0 < q.re) :
    ‖Complex.exp (logAmplitude b q)‖ ≤ 15 := by
  rw [norm_exp]
  exact (Real.exp_le_exp.mpr (logAmplitude_re_le (by linarith) hq)).trans (growthConstant_le hb)

private theorem normalizedAmplitude_parameter_change {r x u v H : ℝ} (hr : 0 < r) (hx : 0 < x)
    (hH : 8 ≤ H) (huv : u ≤ v) (hb : ∀ t ∈ Icc u v, 1/2 ≤ Real.exp t)
    (hw : ∀ t ∈ Icc u v, H ≤ logScale (Real.exp t) r) (k : ℕ) :
    let R := r*(x/H)
    ‖normalizedAmplitude (Real.exp v) r (parameterArgument r x v k)-
      normalizedAmplitude (Real.exp u) r (parameterArgument r x u k)‖ ≤ (18+45*R)*Real.exp R*(v-u) := by
  let R := r*(x/H)
  let q (t : ℝ) := parameterArgument r x t k
  let D (t : ℝ) := Complex.exp (logAmplitude (Real.exp t) (q t))
  let F (t : ℝ) := hyperFactor (Real.exp t) r (q t)
  have hp : 0 < H := by linarith
  have dp : 0 ≤ v-u := sub_nonneg.mpr huv
  have qp (t : ℝ) (ht : t ∈ Icc u v) : 0 < (q t).re :=
    parameterArgument_re_pos hx (hp.trans_le (hw t ht)) k
  have Db (t : ℝ) (ht : t ∈ Icc u v) : ‖D t‖ ≤ 15 := log_factor_norm (hb t ht) (qp t ht)
  have Dd (t : ℝ) (ht : t ∈ Icc u v) : DifferentiableAt ℝ D t ∧ ‖deriv D t‖ ≤ 18 := by
    obtain ⟨d,hd,hdn⟩ := logAmplitude_parameter_derivative hr hx hp (hw t ht) k
    have g : HasDerivAt D (D t*d) t := hd.cexp
    have dn : ‖d‖ ≤ 6/5 := by
      have q : (3/2:ℝ)/H ≤ 3/16 := (div_le_iff₀ hp).mpr (by linarith)
      linarith
    refine ⟨g.differentiableAt,?_⟩
    rw [g.deriv,norm_mul]
    exact (mul_le_mul (Db t ht) dn (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have Dc := (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (Dd t ht).1) (fun t ht => (Dd t ht).2)
      (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  rw [Real.norm_eq_abs,abs_of_nonneg dp] at Dc
  have Fc := hyperFactor_parameter_change hr hx hH huv hw k
  change ‖F v-F u‖ ≤ 3*R*Real.exp R*(v-u) at Fc
  have Fb : ‖F v‖ ≤ Real.exp R := by
    have h := norm_add_le (F v-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h
    have f := norm_hyperFactor_sub_one_le (b := Real.exp v) (Real.exp_pos _) hr.le (qp v (right_mem_Icc.mpr huv))
    have qn : r*‖q v‖ ≤ R := mul_le_mul_of_nonneg_left
      (parameterArgument_norm_le hx hp (hw v (right_mem_Icc.mpr huv)) k) hr.le
    change ‖F v-1‖ ≤ Real.exp (r*‖q v‖)-1 at f
    linarith [Real.exp_le_exp.mpr qn]
  have eq : D v*F v-D u*F u = (D v-D u)*F v+D u*(F v-F u) := by ring
  change ‖D v*F v-D u*F u‖ ≤ _
  rw [eq]
  calc
    _ ≤ ‖D v-D u‖*‖F v‖+‖D u‖*‖F v-F u‖ := by
      simpa only [norm_mul] using norm_add_le ((D v-D u)*F v) (D u*(F v-F u))
    _ ≤ (18*(v-u))*Real.exp R+15*(3*R*Real.exp R*(v-u)) :=
      add_le_add (mul_le_mul Dc Fb (norm_nonneg _) (by positivity))
        (mul_le_mul (Db u (left_mem_Icc.mpr huv)) Fc (norm_nonneg _) (by norm_num))
    _ = _ := by ring

private theorem density_on_path_integrable {r u H m : ℝ} (hr : 0 ≤ r) (hm : 0 < m)
    (hH : 0 < H) (hs : r/H < 1) (hw : H ≤ logScale (Real.exp u) r) (k : ℕ) :
    IntegrableOn (fun x => (density m x:ℂ)*
      normalizedAmplitude (Real.exp u) r (parameterArgument r x u k)) (Ioi 0) := by
  let B := growthConstant (Real.exp u)
  let F (x : ℝ) := normalizedAmplitude (Real.exp u) r (parameterArgument r x u k)
  have I : IntegrableOn (fun x => density m x*Real.exp ((r/H)*x)) (Ioi 0) := by
    simpa only [add_zero,Real.rpow_zero,one_mul] using
      (density_mul_integrable (m := m) (u := 0) (by linarith) hs)
  have P : IntegrableOn (density m) (Ioi 0) := by
    simpa only [Real.rpow_zero,one_mul,zero_mul,Real.exp_zero,mul_one] using
      (density_mul_integrable (m := m) (u := 0) (s := 0) (by linarith) (by norm_num))
  apply (I.const_mul B).mono'
  · have Cf : ContinuousOn F (Ioi 0) := by
      apply (normalizedAmplitude_differentiableOn (Real.exp_pos _) hr).continuousOn.comp
        (continuous_ofReal.div_const _).continuousOn
      exact fun x hx => parameterArgument_re_pos hx (hH.trans_le hw) k
    exact P.ofReal.aestronglyMeasurable.mul (Cf.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with x (hx : 0 < x)
    have d := density_nonneg hm hx
    have W := normalizedAmplitude_bound (b := Real.exp u) (Real.exp_pos _) hr (parameterArgument_re_pos hx (hH.trans_le hw) k)
    have q := mul_le_mul_of_nonneg_left (parameterArgument_norm_le hx hH hw k) hr
    have G := W.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) (Real.exp_pos _).le)
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg d]
    exact (mul_le_mul_of_nonneg_left G d).trans_eq (by dsimp only [B]; ring)

private theorem first_exp_moment {m s : ℝ} (hm : 0 < m) (hs : s < 1) :
    (∫ x in Ioi (0:ℝ), density m x*(x*Real.exp (s*x))) = m*(1-s)⁻¹^(m+1) := by
  have h := integral_power_exp (m := m) (u := 1) (s := s) (by linarith) hs
  rw [Real.Gamma_add_one hm.ne'] at h
  simp only [Real.rpow_one] at h
  rw [h]
  have g := (Real.Gamma_pos_of_pos hm).ne'
  field_simp [g]

theorem meanAmplitude_parameter_change {N : ℕ} (hN : 400 ≤ N) {r u v H : ℝ} (hr : 0 < r)
    (hrN : r ≤ (16*(N:ℝ))⁻¹) (hH : 8 ≤ H) (huv : u ≤ v)
    (hb : ∀ t ∈ Icc u v, 1/2 ≤ Real.exp t) (hw : ∀ t ∈ Icc u v, H ≤ logScale (Real.exp t) r) (k : ℕ) :
    ‖meanAmplitude (Real.exp v) r (shape N) (positiveFrequency (logScale (Real.exp v) r) k)-
      meanAmplitude (Real.exp u) r (shape N) (positiveFrequency (logScale (Real.exp u) r) k)‖ ≤ 20*(v-u) := by
  let s := r/H
  let m := shape N
  let μ := volume.restrict (Ioi (0:ℝ))
  let A (t x : ℝ) := normalizedAmplitude (Real.exp t) r (parameterArgument r x t k)
  let f (x : ℝ) := density m x*Real.exp (s*x)
  let g (x : ℝ) := density m x*(x*Real.exp (s*x))
  have hp : 0 < H := by linarith
  have mp : 0 < m := by dsimp [m,shape]; positivity
  have s0 : 0 ≤ s := div_nonneg hr.le hp.le
  have n400 : (400:ℝ) ≤ N := by exact_mod_cast hN
  have npos : 0 < (128*(N:ℝ)) := by positivity
  have st : s ≤ (128*(N:ℝ))⁻¹ := calc
    _ ≤ r/8 := div_le_div_of_nonneg_left hr.le (by norm_num) hH
    _ ≤ (16*(N:ℝ))⁻¹/8 := div_le_div_of_nonneg_right hrN (by norm_num)
    _ = _ := by rw [div_eq_mul_inv, ← mul_inv_rev]; congr 1; ring
  have s120 : s ≤ (1/120:ℝ) := st.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  have s1 : s < 1 := by linarith
  have L : (1-s)⁻¹^m ≤ 101/100 := (wave_moment_le hN hr.le hrN hH).2
  have L1 : (1-s)⁻¹ ≤ 101/100 := by
    calc
      _ ≤ (1-(1/120:ℝ))⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ ≤ _ := by norm_num
  have K : s*m ≤ 1/120 := by
    apply (le_div_iff₀ (by norm_num : 0 < (120:ℝ))).mpr
    have J : (120*m)*s ≤ 1 := calc
      _ ≤ (128*(N:ℝ))*((128*(N:ℝ))⁻¹) :=
        mul_le_mul (by dsimp [m,shape]; linarith) st s0 npos.le
      _ = _ := mul_inv_cancel₀ npos.ne'
    nlinarith only [J]
  have pow1 : 0 < (1-s)⁻¹ := inv_pos.mpr (sub_pos.mpr s1)
  have moment : s*m*(1-s)⁻¹^(m+1) ≤ 1/100 := calc
    _ = (s*m)*((1-s)⁻¹^m*(1-s)⁻¹) := by rw [Real.rpow_add pow1,Real.rpow_one]
    _ ≤ (1/120:ℝ)*((101/100:ℝ)*(101/100:ℝ)) :=
      mul_le_mul K (mul_le_mul L L1 pow1.le (by norm_num)) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num
  have F : Integrable f μ := by
    change IntegrableOn f (Ioi 0)
    simpa only [f,Real.rpow_zero,one_mul] using
      (density_mul_integrable (m := m) (u := 0) (by linarith) s1)
  have G : Integrable g μ := by
    change IntegrableOn g (Ioi 0)
    simpa only [g,Real.rpow_one] using (density_mul_integrable (m := m) (u := 1) (by linarith) s1)
  have W (t : ℝ) (ht : t ∈ Icc u v) :
      Integrable (fun x => (density m x:ℂ)*A t x) μ := density_on_path_integrable hr.le mp hp s1 (hw t ht) k
  have R : meanAmplitude (Real.exp v) r m (positiveFrequency (logScale (Real.exp v) r) k)-
      meanAmplitude (Real.exp u) r m (positiveFrequency (logScale (Real.exp u) r) k) =
      ∫ x, (density m x:ℂ)*A v x-(density m x:ℂ)*A u x ∂μ := by
    rw [integral_sub (W v (right_mem_Icc.mpr huv)) (W u (left_mem_Icc.mpr huv))]
    rw [meanAmplitude_integral,meanAmplitude_integral]
    rfl
  rw [R]
  have I : Integrable (fun x => (v-u)*(18*f x+(45*s)*g x)) μ :=
    ((F.const_mul 18).add (G.const_mul (45*s))).const_mul _
  have B : ‖∫ x, (density m x:ℂ)*A v x-(density m x:ℂ)*A u x ∂μ‖ ≤
      ∫ x, (v-u)*(18*f x+(45*s)*g x) ∂μ := by
    apply norm_integral_le_of_norm_le I
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
      with x (hx : 0 < x)
    rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg mp hx)]
    have h := normalizedAmplitude_parameter_change hr hx hH huv hb hw k
    change ‖A v x-A u x‖ ≤ _ at h
    refine (mul_le_mul_of_nonneg_left h (density_nonneg mp hx)).trans_eq ?_
    dsimp only [f,g,s]
    rw [show r*(x/H) = (r/H)*x by ring]
    ring
  have ei : (∫ x, (v-u)*(18*f x+(45*s)*g x) ∂μ) =
      (v-u)*(18*(1-s)⁻¹^m+(45*s)*(m*(1-s)⁻¹^(m+1))) := by
    have Aint : (∫ x, 18*f x+(45*s)*g x ∂μ) =
      (∫ x, (18:ℝ)*f x ∂μ)+(∫ x, 45*s*g x ∂μ) :=
      integral_add (F.const_mul 18) (G.const_mul (45*s))
    calc
      _ = (v-u)*(∫ x, 18*f x+(45*s)*g x ∂μ) := integral_const_mul _ _
      _ = _ := by
        rw [Aint,integral_const_mul,integral_const_mul]
        change _ * (18*(∫ x in Ioi (0:ℝ), density m x*Real.exp (s*x))+
          (45*s)*(∫ x in Ioi (0:ℝ), density m x*(x*Real.exp (s*x)))) = _
        rw [integral_exp mp s1,first_exp_moment mp s1]
  apply B.trans
  rw [ei,mul_comm (v-u)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr huv)
  linarith only [L,moment]

end GLZ.WaveNodes
