module

public import GLZ.BetaGeometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The Beta time near its minimum has an exact quadratic factorization
with an entire factor. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set MeasureTheory

noncomputable def stationaryEta (g : ℝ) : ℝ := (1-(betaStationary g)^2)⁻¹

noncomputable def stationaryScale (g : ℝ) : ℝ := (g^2+2*stationaryEta g)/2

noncomputable def stationarySkew (g : ℝ) : ℝ := g*stationaryEta g/(2*stationaryScale g)

theorem stationaryEta_ge_one (g : ℝ) : 1 ≤ stationaryEta g := by
  have h := (betaStationary_spec g).1
  unfold stationaryEta
  rw [← one_div,le_div_iff₀ h]
  nlinarith only [sq_nonneg (betaStationary g)]

theorem stationaryScale_ge_one (g : ℝ) : 1 ≤ stationaryScale g := by
  unfold stationaryScale
  nlinarith only [stationaryEta_ge_one g,sq_nonneg g]

theorem stationarySkew_bounds {g : ℝ} (hg : 0 ≤ g) :
    0 ≤ stationarySkew g ∧ stationarySkew g ≤ g/2 := by
  have hη : (0:ℝ) < stationaryEta g := zero_lt_one.trans_le (stationaryEta_ge_one g)
  have hm : (0:ℝ) < stationaryScale g := zero_lt_one.trans_le (stationaryScale_ge_one g)
  unfold stationarySkew
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (mul_pos (by norm_num) hm)).mpr
  have hl : stationaryEta g ≤ stationaryScale g := by
    unfold stationaryScale
    nlinarith only [sq_nonneg g]
  nlinarith only [mul_le_mul_of_nonneg_left hl hg]

noncomputable def relativeBeta (g : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((g:ℂ)*w)*(1-(g:ℂ)*w-(stationaryEta g:ℂ)*w^2)

theorem relativeBeta_time (g : ℝ) {x : ℝ} (hx : x ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    relativeBeta g ((Real.sin x-betaStationary g:ℝ):ℂ) = (Real.exp (-angularTime g x):ℂ) := by
  let z := Real.sin x
  let Z := betaStationary g
  have cp := Real.cos_pos_of_mem_Ioo hx
  have zz : 1-z^2 = (Real.cos x)^2 := by nlinarith only [Real.sin_sq_add_cos_sq x]
  have zp : 0 < 1-z^2 := by rw [zz]; positivity
  obtain ⟨Zp,stat,pk⟩ := betaStationary_spec g
  change 0 < 1-Z^2 at Zp
  change g*(1-Z^2) = 2*Z at stat
  change betaPeak g = g*Z+Real.log (1-Z^2) at pk
  have lg : 2*Real.log (Real.cos x) = Real.log (1-z^2) := by rw [zz,Real.log_pow]; norm_num
  have e : -angularTime g x = g*(z-Z)+(Real.log (1-z^2)-Real.log (1-Z^2)) := by
    unfold angularTime
    rw [pk,lg]
    change -(g*Z+Real.log (1-Z^2)-g*z-Real.log (1-z^2)) = _
    ring
  have Q : 1-g*(z-Z)-stationaryEta g*(z-Z)^2 = (1-z^2)/(1-Z^2) := by
    unfold stationaryEta
    change 1-g*(z-Z)-(1-Z^2)⁻¹*(z-Z)^2 = _
    rw [show g = 2*Z/(1-Z^2) from (eq_div_iff Zp.ne').mpr stat]
    field_simp [Zp.ne']
    ring
  change relativeBeta g ((z-Z:ℝ):ℂ) = _
  rw [e,Real.exp_add,Real.exp_sub,Real.exp_log zp,Real.exp_log Zp,← Q,ofReal_mul]
  unfold relativeBeta
  push_cast
  rfl

theorem relativeBeta_derivative (g : ℝ) (w : ℂ) :
    HasDerivAt (relativeBeta g)
      (-(2*(stationaryScale g:ℂ))*w*Complex.exp ((g:ℂ)*w)*(1+(stationarySkew g:ℂ)*w)) w := by
  have h := hasDerivAt_id w
  have E := (h.const_mul (g:ℂ)).cexp
  have P := (((h.const_mul (g:ℂ)).const_sub 1).sub ((h.pow 2).const_mul (stationaryEta g:ℂ)))
  have D := E.mul P
  change HasDerivAt (relativeBeta g) _ w at D
  convert D using 1
  simp only [Pi.sub_apply,Pi.pow_apply,id_eq,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have C : (stationaryScale g:ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (zero_lt_one.trans_le (stationaryScale_ge_one g)).ne'
  have U : (2*(stationaryScale g:ℂ))*(stationarySkew g:ℂ) = (g:ℂ)*(stationaryEta g:ℂ) := by
    simp only [stationarySkew,ofReal_div,ofReal_mul,ofReal_ofNat]
    field_simp [C]
  have V : 2*(stationaryScale g:ℂ) = (g:ℂ)^2+2*(stationaryEta g:ℂ) := by
    unfold stationaryScale
    push_cast
    ring
  calc
    _ = -w*Complex.exp ((g:ℂ)*w)*(2*(stationaryScale g:ℂ)+
        ((2*(stationaryScale g:ℂ))*(stationarySkew g:ℂ))*w) := by ring
    _ = _ := by rw [U,V]; ring

noncomputable def betaQuadraticKernel (g : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)*Complex.exp ((g:ℂ)*w*(x:ℂ))*(1+(stationarySkew g:ℂ)*w*(x:ℂ))

noncomputable def betaQuadraticFactor (g : ℝ) (w : ℂ) : ℂ :=
  2*(∫ x in (0:ℝ)..1, betaQuadraticKernel g w x)

theorem relativeBeta_quadratic (g : ℝ) (w : ℂ) :
    1-relativeBeta g w = (stationaryScale g:ℂ)*w^2*betaQuadraticFactor g w := by
  let F (x : ℝ) := relativeBeta g (w*(x:ℂ))
  let k := betaQuadraticKernel g w
  let C : ℂ := -(2*(stationaryScale g:ℂ))*w^2
  have D (x : ℝ) : HasDerivAt F (C*k x) x := by
    have W : HasDerivAt (fun t : ℝ => w*(t:ℂ)) w x := by
      have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using h.const_mul w
    have h := (relativeBeta_derivative g (w*(x:ℂ))).comp x W
    change HasDerivAt F _ x at h
    convert h using 1
    unfold C k betaQuadraticKernel
    rw [show (g:ℂ)*(w*(x:ℂ)) = (g:ℂ)*w*(x:ℂ) by ring]
    ring
  have cK : Continuous k := by unfold k betaQuadraticKernel; fun_prop
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := 0) (b := 1) (fun x _ => D x) ((continuous_const.mul cK).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at E
  have F₀ : F 0 = 1 := by simp [F,relativeBeta]
  have F₁ : F 1 = relativeBeta g w := by simp [F]
  rw [F₀,F₁] at E
  dsimp only [C] at E
  change 1-relativeBeta g w = (stationaryScale g:ℂ)*w^2*(2*(∫ x in (0:ℝ)..1, k x))
  linear_combination E

end GLZ.WaveNodes
