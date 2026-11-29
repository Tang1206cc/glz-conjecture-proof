module

public import GLZ.BetaDensity
public import GLZ.BetaInverseExponential

/-! At the small real times used in the density estimate, the two angular
branches are the opposite real coordinate values of the local inverse. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

noncomputable def betaDisplacement (g x : ℝ) : ℝ := Real.sin x-betaStationary g

noncomputable def betaLocalRadius (g t : ℝ) : ℝ :=
  Real.sqrt ((1-Real.exp (-t))/stationaryScale g)

theorem betaLocalRadius_bounds (g : ℝ) {t : ℝ} (ht : 0 < t) (h : t ≤ 1/256) :
    0 < betaLocalRadius g t ∧ betaLocalRadius g t ≤ 1/16 := by
  have e : 0 < 1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have s : 0 < stationaryScale g := zero_lt_one.trans_le (stationaryScale_ge_one g)
  unfold betaLocalRadius
  refine ⟨Real.sqrt_pos.mpr (div_pos e s),?_⟩
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/16)).mpr
  have E : 1-Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  have D := div_le_self e.le (stationaryScale_ge_one g)
  nlinarith only [D,E,h]

private theorem stationary_bounds {g : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100)) :
    0 ≤ betaStationary g ∧ betaStationary g ≤ 71/200 := by
  have rt : 1 ≤ Real.sqrt (1+g^2) := by
    calc
      _ = Real.sqrt 1 := by simp
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg g))
  have den : 0 < 1+Real.sqrt (1+g^2) := by positivity
  unfold betaStationary
  refine ⟨div_nonneg hg.1 den.le,?_⟩
  apply (div_le_iff₀ den).mpr
  linarith only [hg.2,rt]

private theorem lower_time_at_edge {g x : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hw : |betaDisplacement g x| = 1/2) :
    1/256 < angularTime g x := by
  let w := betaDisplacement g x
  have N : ‖(w:ℂ)‖ = 1/2 := by rw [norm_real,Real.norm_eq_abs,hw]
  have Q := (betaQuadratic_ball_bounds hg N.le).1
  have qr : 493/1000 ≤ (betaQuadraticFactor g (w:ℂ)).re := by
    have q := (abs_le.mp ((abs_re_le_norm _).trans Q)).1
    rw [sub_re,one_re] at q
    linarith only [q]
  have S : w^2 = 1/4 := by
    calc
      _ = |w|^2 := (sq_abs w).symm
      _ = _ := by rw [hw]; norm_num
  have E := congrArg Complex.re (relativeBeta_quadratic g (w:ℂ))
  have B : relativeBeta g (w:ℂ) = (Real.exp (-angularTime g x):ℂ) := relativeBeta_time g hx
  rw [B] at E
  simp only [sub_re,one_re,ofReal_re,← ofReal_pow,← ofReal_mul,mul_re,ofReal_im,zero_mul,sub_zero] at E
  rw [S] at E
  have L := mul_le_mul (stationaryScale_ge_one g) qr (by norm_num : (0:ℝ) ≤ 493/1000)
    (zero_le_one.trans (stationaryScale_ge_one g))
  have U := Real.add_one_le_exp (-angularTime g x)
  nlinarith only [E,L,U]

theorem betaTime_displacements_small {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (h : t ≤ 1/256) :
    betaDisplacement g (betaTimeLeft g t) ∈ Ioo (-(1/2:ℝ)) 0 ∧
      betaDisplacement g (betaTimeRight g t) ∈ Ioo (0:ℝ) (1/2) := by
  let z := betaStationary g
  let x₀ := stationaryAngle g
  let l := Real.arcsin (z-1/2)
  let r := Real.arcsin (z+1/2)
  let x := betaTimeLeft g t
  let y := betaTimeRight g t
  obtain ⟨z₀,z₁⟩ := stationary_bounds hg
  change 0 ≤ z at z₀
  change z ≤ 71/200 at z₁
  have G : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith [hg.2]
  obtain ⟨h₀,_,_⟩ := stationaryAngle_spec g
  obtain ⟨X,tx⟩ := betaTimeLeft_spec G ht
  obtain ⟨Y,ty⟩ := betaTimeRight_spec G ht
  have L : z-1/2 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have R : z+1/2 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
  have p {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) : Real.arcsin w ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by have U := Real.arcsin_lt_pi_div_two.mpr (show -w < 1 by linarith [hw.1])
        rw [Real.arcsin_neg] at U
        linarith only [U],
      Real.arcsin_lt_pi_div_two.mpr hw.2⟩
  have hl : l ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := p L
  have hr : r ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := p R
  have l0 : l < x₀ := Real.arcsin_lt_arcsin L.1.le (by linarith) (by linarith)
  have r0 : x₀ < r := Real.arcsin_lt_arcsin (by linarith) (by linarith) R.2.le
  have sl : Real.sin l = z-1/2 := Real.sin_arcsin L.1.le L.2.le
  have sr : Real.sin r = z+1/2 := Real.sin_arcsin R.1.le R.2.le
  have S₀ : Real.sin x₀ = z := Real.sin_arcsin (by linarith) (by linarith)
  have tl : 1/256 < angularTime g l := by
    apply lower_time_at_edge hg hl
    rw [betaDisplacement,sl]
    change |z-1/2-z| = _
    rw [show z-1/2-z = -(1/2) by ring]
    norm_num
  have tr : 1/256 < angularTime g r := by
    apply lower_time_at_edge hg hr
    rw [betaDisplacement,sr]
    change |z+1/2-z| = _
    rw [show z+1/2-z = 1/2 by ring]
    norm_num
  have xl : l < x := by
    by_contra! h'
    have le := (angularTime_antiOn_left G).antitoneOn ⟨X.1,X.2.le⟩ ⟨hl.1,l0.le⟩ h'
    change angularTime g l ≤ angularTime g x at le
    change angularTime g x = t at tx
    linarith only [le,tx,tl,h]
  have yr : y < r := by
    by_contra! h'
    have le := (angularTime_monoOn_right G).monotoneOn ⟨r0.le,hr.2⟩ ⟨Y.1.le,Y.2⟩ h'
    change angularTime g r ≤ angularTime g y at le
    change angularTime g y = t at ty
    linarith only [le,ty,tr,h]
  have xx : x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨X.1.le,X.2.le.trans h₀.2.le⟩
  have yy : y ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨h₀.1.le.trans Y.1.le,Y.2.le⟩
  have c₀ : x₀ ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨h₀.1.le,h₀.2.le⟩
  have a₁ := Real.strictMonoOn_sin ⟨hl.1.le,hl.2.le⟩ xx xl
  have a₂ := Real.strictMonoOn_sin xx c₀ X.2
  have b₁ := Real.strictMonoOn_sin c₀ yy Y.1
  have b₂ := Real.strictMonoOn_sin yy ⟨hr.1.le,hr.2.le⟩ yr
  rw [sl] at a₁
  rw [S₀] at a₂ b₁
  rw [sr] at b₂
  change Real.sin x-z ∈ Ioo (-(1/2:ℝ)) 0 ∧ Real.sin y-z ∈ Ioo (0:ℝ) (1/2)
  exact ⟨⟨by linarith only [a₁],by linarith only [a₂]⟩,⟨by linarith only [b₁],by linarith only [b₂]⟩⟩

theorem betaLocalCoordinate_sq_real (g : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    (betaLocalCoordinate g (betaDisplacement g x:ℂ))^2 =
      (((1-Real.exp (-angularTime g x))/stationaryScale g:ℝ):ℂ) := by
  let w := (betaDisplacement g x:ℂ)
  have p : 0 < stationaryScale g := zero_lt_one.trans_le (stationaryScale_ge_one g)
  rw [betaLocalCoordinate,mul_pow,betaSquareRoot_sq,ofReal_div,ofReal_sub,ofReal_one]
  apply (eq_div_iff (ofReal_ne_zero.mpr p.ne')).mpr
  rw [← relativeBeta_time g hx]
  calc
    _ = (stationaryScale g:ℂ)*w^2*betaQuadraticFactor g w := by change w^2*_*_ = _; ring
    _ = _ := (relativeBeta_quadratic g w).symm

private theorem localCoordinate_branch {g t x : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (h : t ≤ 1/256) (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2))
    (hx' : angularTime g x = t) (H : |betaDisplacement g x| < 1/2) :
    betaLocalCoordinate g (betaDisplacement g x:ℂ) =
      if betaDisplacement g x < 0 then -(betaLocalRadius g t:ℂ) else (betaLocalRadius g t:ℂ) := by
  let u := betaDisplacement g x
  let p := betaLocalRadius g t
  let P := betaLocalCoordinate g (u:ℂ)
  have hp := (betaLocalRadius_bounds g ht h).1
  have q : p^2 = (1-Real.exp (-t))/stationaryScale g := by
    unfold p betaLocalRadius
    exact Real.sq_sqrt (div_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)))
      (zero_le_one.trans (stationaryScale_ge_one g)))
  have eq : P^2 = (p:ℂ)^2 := by
    unfold P
    change (betaLocalCoordinate g (betaDisplacement g x:ℂ))^2 = _
    rw [betaLocalCoordinate_sq_real g hx,hx',← ofReal_pow,q]
  have hnorm : ‖(u:ℂ)‖ ≤ 1/2 := by rw [norm_real,Real.norm_eq_abs]; exact H.le
  have R : 0 < (betaSquareRoot g (u:ℂ)).re :=
    (show (0:ℝ) < 7/10 by norm_num).trans_le (betaSquareRoot_bounds hg hnorm).1
  have re : P.re = u*(betaSquareRoot g (u:ℂ)).re := by
    unfold P betaLocalCoordinate
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  by_cases hn : u < 0
  · rw [ite_eq_left hn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
    · have Pn := mul_neg_of_neg_of_pos hn R
      rw [← re,e,ofReal_re] at Pn
      exact ((not_lt_of_ge hp.le) Pn).elim
    · exact e
  · rw [ite_eq_right hn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e | e
    · exact e
    · have Pn := mul_nonneg (le_of_not_gt hn) R.le
      rw [← re,e,neg_re,ofReal_re] at Pn
      linarith only [Pn,hp]

theorem betaTime_localInverse {g t : ℝ} (hg : g ∈ Icc (0:ℝ) (71/100))
    (ht : 0 < t) (h : t ≤ 1/256) :
    (betaDisplacement g (betaTimeLeft g t):ℂ) =
        betaLocalInverse g (-(betaLocalRadius g t:ℂ)) ∧
      (betaDisplacement g (betaTimeRight g t):ℂ) =
        betaLocalInverse g (betaLocalRadius g t:ℂ) := by
  have G : |g| ≤ 1 := by rw [abs_of_nonneg hg.1]; linarith [hg.2]
  obtain ⟨P,U⟩ := betaLocalRadius_bounds g ht h
  obtain ⟨L,R⟩ := betaTime_displacements_small hg ht h
  obtain ⟨x,tx⟩ := betaTimeLeft_spec G ht
  obtain ⟨y,ty⟩ := betaTimeRight_spec G ht
  have D := (stationaryAngle_spec g).1
  have l : |betaDisplacement g (betaTimeLeft g t)| < 1/2 :=
    abs_lt.mpr ⟨L.1,L.2.trans (by norm_num)⟩
  have r : |betaDisplacement g (betaTimeRight g t)| < 1/2 :=
    abs_lt.mpr ⟨(by norm_num : -(1/2:ℝ) < 0).trans R.1,R.2⟩
  have u : ‖(betaLocalRadius g t:ℂ)‖ ≤ 3504/10000 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos P]
    linarith only [U]
  have v : ‖-(betaLocalRadius g t:ℂ)‖ ≤ 3504/10000 := by simpa only [norm_neg] using u
  have E₁ := localCoordinate_branch hg ht h ⟨x.1,x.2.trans D.2⟩ tx l
  have E₂ := localCoordinate_branch hg ht h ⟨D.1.trans y.1,y.2⟩ ty r
  rw [ite_eq_left L.2] at E₁
  rw [ite_eq_right (not_lt_of_ge R.1.le)] at E₂
  exact ⟨(betaLocalCoordinate_inverse_exists hg v).unique
      ⟨by rw [norm_real,Real.norm_eq_abs]; exact l,E₁⟩ (betaLocalInverse_spec hg v),
    (betaLocalCoordinate_inverse_exists hg u).unique
      ⟨by rw [norm_real,Real.norm_eq_abs]; exact r,E₂⟩ (betaLocalInverse_spec hg u)⟩

end GLZ.WaveNodes
