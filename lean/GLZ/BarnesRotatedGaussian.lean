module

public import GLZ.BarnesRotatedSegment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

/-! After rotating the central segment the normalized Barnes error is
small enough for the exterior projection. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set Filter MeasureTheory GLZ.RationalIntervals

private theorem exp_neg_eight_le : Real.exp (-8) ≤ 1/2800 := by
  have A := (expHornerBound_contains (q := 2) (by decide +kernel)).1
  have Q : (73/10:ℚ) ≤ (expHornerBound 2).lower := by decide +kernel
  have E := (Rat.cast_le (K := ℝ)).mpr Q
  push_cast at A E
  have L := pow_le_pow_left₀ (show (0:ℝ) ≤ 73/10 by norm_num) (E.trans A) 4
  rw [← Real.exp_nat_mul] at L
  norm_num at L
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num : (0:ℝ) < 2800) (by linarith only [L])

private theorem normalize_barnes_tails {R : ℝ} (hR : 160 ≤ R) :
    let k := Real.sqrt R/Real.sqrt (2*Real.pi)
    k*(40*Real.exp (-R/20)/R) ≤ 1/1000 ∧
      k*((3/2)*Real.exp (-R/20)) ≤ 3/1000 := by
  let S := Real.sqrt R
  let C := Real.sqrt (2*Real.pi)
  have Rp : 0 < R := by linarith only [hR]
  have Sq : S^2 = R := Real.sq_sqrt Rp.le
  have Sp : 0 < S := Real.sqrt_pos.mpr Rp
  have Cb : 5/2 ≤ C := by
    unfold C
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith only [Real.pi_gt_d2]
  have Cp : 0 < C := by linarith only [Cb]
  have Sl : 12 ≤ S := (Real.le_sqrt (by norm_num) Rp.le).mpr (by linarith only [hR])
  have E : Real.exp (-R/20) ≤ 1/2800 :=
    (Real.exp_le_exp.mpr (by linarith only [hR])).trans exp_neg_eight_le
  have B : S ≤ 13*Real.exp ((R-160)/20) := by
    have Q : Real.sqrt 160 ≤ (13:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have A : S ≤ (Real.sqrt 160)*(R/160) := by
      apply (sq_le_sq₀ Sp.le (by positivity)).mp
      rw [Sq,mul_pow,Real.sq_sqrt (by norm_num)]
      nlinarith only [mul_nonneg Rp.le (sub_nonneg.mpr hR)]
    apply A.trans
    have h : R/160 ≤ Real.exp ((R-160)/20) := by
      have X := Real.add_one_le_exp ((R-160)/20)
      linarith only [X,hR]
    exact mul_le_mul Q h (by positivity) (by norm_num)
  have P : S*Real.exp (-R/20) ≤ 13*(1/2800) := by
    have e := mul_le_mul_of_nonneg_right B (Real.exp_pos (-R/20)).le
    rw [mul_assoc,← Real.exp_add,show (R-160)/20+(-R/20) = -8 by ring] at e
    exact e.trans (mul_le_mul_of_nonneg_left exp_neg_eight_le (by norm_num))
  change S/C*(40*Real.exp (-R/20)/R) ≤ 1/1000 ∧
    S/C*((3/2)*Real.exp (-R/20)) ≤ 3/1000
  constructor
  · rw [show S/C*(40*Real.exp (-R/20)/R) = 40*Real.exp (-R/20)/(C*S) by
      rw [← Sq]; field_simp [Sp.ne',Cp.ne']]
    apply (div_le_iff₀ (mul_pos Cp Sp)).mpr
    have H := mul_le_mul Cb Sl (show (0:ℝ) ≤ 12 by norm_num) Cp.le
    linarith only [E,H]
  · rw [show S/C*((3/2)*Real.exp (-R/20)) = ((3/2)*(S*Real.exp (-R/20)))/C by ring]
    apply (div_le_iff₀ Cp).mpr
    linarith only [P,Cb]

theorem barnesGaussianNormalized_error_rotated {K : ℝ} (hK : 0 ≤ K) {w : ℂ}
    (hw : 0 < w.re) (hc : (3/10)*‖w‖ ≤ w.re)
    (hR : 160 ≤ ‖(barnesCurvature K 1:ℂ)*w‖) :
    ‖barnesGaussianNormalized K 1 w-1‖ ≤ 1/50 := by
  let A := barnesCurvature K 1
  let z := (A:ℂ)*w
  let R := ‖z‖
  let b := K/A
  let v := barnesGaussianDirection z
  let F (u : ℂ) := Complex.exp (-z*complexBarnesAction b u)
  let f (t : ℝ) := F (t:ℂ)
  let H (t : ℝ) : ℂ := Real.exp (-R*t^2/2)
  let e (t : ℝ) := Real.exp (-((3/10)*R)*(1/10+(39/100)*(t-1/2)))
  let p := z^(1/2:ℂ)/(Real.sqrt (2*Real.pi):ℂ)
  let c := Real.sqrt R/Real.sqrt (2*Real.pi)
  let d : ℝ := 3/4
  have hp : 0 < A := by unfold A barnesCurvature; positivity
  have zp : 0 < z.re := by simpa only [z,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos hp hw
  have Rp : 0 < R := zp.trans_le (re_le_norm _)
  have C : (3/10)*R ≤ z.re := by
    unfold R z
    rw [norm_mul,norm_real,Real.norm_of_nonneg hp.le,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hc hp.le]
  have hb : b ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hK hp.le,(div_le_one hp).mpr ?_⟩
    unfold A barnesCurvature
    exact (Real.le_sqrt hK (by positivity)).mpr (by nlinarith only [sq_nonneg (1:ℝ)])
  have d₀ : 0 ≤ d := by norm_num [d]
  have J (t : ℝ) : f t = Complex.exp (-w*(barnesAction K 1 t:ℂ)) := by
    have E : complexBarnesAction b (t:ℂ) = (barnesNormalizedAction b t:ℂ) := by
      unfold complexBarnesAction barnesNormalizedAction
      push_cast
      rfl
    unfold f F
    rw [E,barnesAction_eq_normalized K one_pos,ofReal_mul]
    congr 1
    unfold z b A
    ring
  have intJ : barnesSaddleIntegral K 1 w = ∫ t, f t := by unfold barnesSaddleIntegral; simp_rw [J]
  have if₀ : Integrable f := by
    rw [show f = _ from funext J]
    exact (norm_barnesSaddleIntegral_le K one_pos hw).1
  have if₁ : IntegrableOn (fun t => f (-t)) (Ioi d) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable if₀).integrableOn
  have iH : Integrable H := by
    have I := integrable_exp_neg_mul_sq (b := R/2) (by positivity)
    have E : H = fun t : ℝ => (Real.exp (-(R/2)*t^2):ℂ) := by
      funext t
      unfold H
      congr 2
      ring
    rw [E]
    exact Complex.ofRealCLM.integrable_comp I
  have iH' : IntegrableOn (fun t => H (-t)) (Ioi d) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable iH).integrableOn
  have T (t : ℝ) : e t =
      Real.exp ((57/2000)*R)*Real.exp (-(117/1000)*R*t) := by
    unfold e
    rw [← Real.exp_add]
    congr 1
    ring
  have ef : IntegrableOn e (Ioi d) := by
    rw [show e = _ from funext T]
    exact (integrableOn_exp_mul_Ioi (a := -(117/1000)*R) (by linarith only [Rp]) d).const_mul _
  have em : (∫ t in Ioi d, e t) = Real.exp (-(237/4000)*R)/((117/1000)*R) := by
    simp_rw [T]
    rw [integral_const_mul,integral_exp_mul_Ioi (by linarith only [Rp])]
    simp only [neg_mul,neg_div_neg_eq]
    rw [← mul_div_assoc,← Real.exp_add]
    congr 2
    unfold d
    ring
  have bound (x t : ℝ) (ht : t ∈ Ioi d) (ex : |x| = t) :
      ‖f x‖ ≤ e t ∧ ‖H x‖ ≤ e t := by
    have ht' : (1/2:ℝ) ≤ t := by change (3/4:ℝ) < t at ht; linarith only [ht]
    let M : ℝ := 1/10+(39/100)*(t-1/2)
    have M₀ : 0 ≤ M := by unfold M; linarith only [ht']
    have f₀ : M ≤ barnesNormalizedAction b x := by
      have H := barnesNormalizedAction_linear hb (ex.symm ▸ ht')
      rwa [ex] at H
    have G : M ≤ x^2/2 := by
      have sq := sq_nonneg (|x|-1/2)
      rw [sub_sq,sq_abs,ex] at sq
      unfold M
      nlinarith only [sq,ht']
    have K₁ : ((3/10)*R)*M ≤ z.re*barnesNormalizedAction b x :=
      mul_le_mul C f₀ M₀ zp.le
    have K₂ : ((3/10)*R)*M ≤ R*(x^2/2) :=
      mul_le_mul (by linarith only [Rp]) G M₀ Rp.le
    have act : complexBarnesAction b (x:ℂ) = (barnesNormalizedAction b x:ℂ) := by
      unfold complexBarnesAction barnesNormalizedAction
      push_cast
      rfl
    constructor
    · unfold f F
      rw [act,norm_exp,mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
      exact Real.exp_le_exp.mpr (by change _ ≤ -((3/10)*R)*M; linarith only [K₁])
    · unfold H
      rw [norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by change _ ≤ -((3/10)*R)*M; linarith only [K₂])
  have tailF := norm_integral_sub_central_le d₀ if₀ if₁ ef (fun t ht => by
    have tp : 0 < t := d₀.trans_lt ht
    exact ⟨(bound t t ht (abs_of_pos tp)).1,(bound (-t) t ht (by rw [abs_neg,abs_of_pos tp])).1⟩)
  have tailH := norm_integral_sub_central_le d₀ iH iH' ef (fun t ht => by
    have tp : 0 < t := d₀.trans_lt ht
    exact ⟨(bound t t ht (abs_of_pos tp)).2,(bound (-t) t ht (by rw [abs_neg,abs_of_pos tp])).2⟩)
  obtain ⟨vn,vs,vp,vr⟩ := barnesGaussianDirection_sq zp
  have vr' : (4/5:ℝ) ≤ v.re := by
    have sqv : normSq v = 1 := by rw [← Complex.sq_norm,vn,one_pow]
    have d : (v^2).re = z.re/R := by
      have n : v^2 ≠ 0 := by
        apply pow_ne_zero
        intro e
        have N : ‖v‖ = 1 := vn
        rw [e,norm_zero] at N
        norm_num at N
      have H : z = (R:ℂ)*(v^2)⁻¹ := by rw [← vs,mul_assoc,mul_inv_cancel₀ n,mul_one]
      have E : z.re = ((R:ℂ)*(v^2)⁻¹).re := congrArg Complex.re H
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re] at E
      rw [← Complex.sq_norm,norm_pow,show ‖v‖ = 1 from vn,one_pow,one_pow,div_one] at E
      exact (eq_div_iff Rp.ne').mpr (by linarith only [E])
    rw [pow_two,mul_re] at d
    apply (sq_le_sq₀ (by norm_num) vr).mp
    have E := normSq_apply v
    rw [sqv] at E
    have X := (le_div_iff₀ Rp).mpr C
    nlinarith only [d,E,X]
  have vb : ‖v-1‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im,sub_zero]
    have E : normSq v = 1 := by rw [← Complex.sq_norm,vn,one_pow]
    rw [normSq_apply] at E
    nlinarith only [E,vr']
  have dF : Differentiable ℂ F := by unfold F complexBarnesAction; fun_prop
  have Rot := norm_finite_symmetric_rotation_le dF d₀ (v := v) (M := Real.exp (-R/20)) (fun t ht => by
    have E := barnesConnector_real_lower zp C hb vn vs vr ht
    dsimp only
    rw [show (d:ℂ) = (3/4:ℂ) by norm_num [d]]
    refine ⟨?_,?_⟩
    · unfold F; rw [norm_exp,neg_mul,neg_re]; exact Real.exp_le_exp.mpr (by linarith only [E.1])
    · unfold F; rw [norm_exp,neg_mul,neg_re]; exact Real.exp_le_exp.mpr (by linarith only [E.2]))
  have rot : ‖(∫ t in -d..d, f t)-v*(∫ t in -d..d, F (v*(t:ℂ)))‖ ≤ (3/2)*Real.exp (-R/20) :=
    Rot.trans (by have E := mul_le_mul_of_nonneg_right vb (Real.exp_pos (-R/20)).le; unfold d; linarith only [E])
  have tail : 4*(∫ t in Ioi d, e t) ≤ 40*Real.exp (-R/20)/R := by
    rw [em]
    have D := Real.exp_le_exp.mpr (show -(237/4000)*R ≤ -R/20 by linarith only [Rp])
    apply (le_div_iff₀ Rp).mpr
    rw [show 4*(Real.exp (-(237/4000)*R)/((117/1000)*R))*R =
        (4000/117)*Real.exp (-(237/4000)*R) by field_simp [Rp.ne']; ring]
    have E := Real.exp_pos (-R/20)
    linarith only [D,E]
  have gp : p*v*(∫ t, H t) = 1 := by
    have E : (∫ t, H t) = (Real.sqrt (2*Real.pi)/Real.sqrt R:ℝ) := by
      have q (t : ℝ) : H t = (Real.exp (-(R/2)*t^2):ℂ) := by unfold H; congr 2; ring
      simp_rw [q]
      rw [integral_complex_ofReal (f := fun t : ℝ => Real.exp (-(R/2)*t^2)),
        integral_gaussian,show Real.pi/(R/2) = (2*Real.pi)/R by ring,
        Real.sqrt_div (by positivity : 0 ≤ 2*Real.pi)]
    have V : z^(1/2:ℂ)*v = (Real.sqrt R:ℂ) := vp
    unfold p
    rw [div_mul_eq_mul_div,V,E,ofReal_div]
    field_simp [ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Rp).ne',
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2*Real.pi)).ne']
  have cp : 0 ≤ c := by unfold c; positivity
  have np : ‖p‖ = c := by
    unfold p c R
    rw [norm_div,show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,norm_cpow_real,← Real.sqrt_eq_rpow,
      norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have A₀ := barnes_rotated_segment_normalized Rp vn vs hb
  change c*‖(∫ t in -d..d, F (v*(t:ℂ)))-(∫ t in -d..d, H t)‖ ≤ (5/2)/R at A₀
  have E₀ := normalize_barnes_tails hR
  change ‖p*barnesSaddleIntegral K 1 w-1‖ ≤ _
  rw [← gp,intJ,mul_assoc p v,← mul_sub,norm_mul,np]
  let X := ∫ t, f t
  let Y := ∫ t in -d..d, f t
  let Z := ∫ t in -d..d, F (v*(t:ℂ))
  let L := ∫ t in -d..d, H t
  let M := ∫ t, H t
  change c*‖X-v*M‖ ≤ 1/50
  rw [show X-v*M = (X-Y)+(Y-v*Z)+v*(Z-L)+v*(L-M) by ring]
  have last : ‖v*(L-M)‖ = ‖M-L‖ := by rw [norm_mul,vn,one_mul,norm_sub_rev]
  have middle : ‖v*(Z-L)‖ = ‖Z-L‖ := by rw [norm_mul,vn,one_mul]
  have sum_bound (a b c d : ℂ) : ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
    (norm_add_le (a+b+c) d).trans (add_le_add
      ((norm_add_le (a+b) c).trans (add_le_add (norm_add_le a b) le_rfl)) le_rfl)
  apply (mul_le_mul_of_nonneg_left (sum_bound (X-Y) (Y-v*Z) (v*(Z-L)) (v*(L-M))) cp).trans
  rw [last,middle]
  have a := mul_le_mul_of_nonneg_left (add_le_add tailF tailH) cp
  have b := mul_le_mul_of_nonneg_left tail cp
  have r := mul_le_mul_of_nonneg_left rot cp
  have Rb : (5/2)/R ≤ 1/64 := (div_le_iff₀ Rp).mpr (by linarith only [hR])
  change c*((‖X-Y‖+‖Y-v*Z‖)+‖Z-L‖+‖M-L‖) ≤ 1/50
  change c*(‖X-Y‖+‖M-L‖) ≤ _ at a
  change c*‖Y-v*Z‖ ≤ _ at r
  change c*‖Z-L‖ ≤ _ at A₀
  nlinarith only [a,b,r,E₀.1,E₀.2,A₀.trans Rb]

end GLZ.WaveNodes
