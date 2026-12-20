import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N21_3ModeRad

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Complex
open scoped NNReal Real

/-! # Node 21.3: the second coefficient along the ray (IG.tex (first))

For a map `h` with `h(0) = 0` let `coef2 h = (dslope h 0)'(0)`, the coefficient of `z²`.

* `coef2_comp`: `coef2 (R ∘ φ) = coef2 φ · R'(0) + φ'(0)² coef2 R`;
* `kCoef_eq`: `k_s = e^{−s} coef2 (cInv_s)`, the coefficient in `cInv_s(z) = eˢ z(1 + k_s z + …)`;
* `kCoef_add`: along a generated ray `cInv_{s+t} = R_t ∘ cInv_s` near `0`, `R_t` the radial map of
  the inward driver, so `k_{s+t} = k_s + e^{s−t} coef2 R_t`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

/-- The coefficient of `z²` of a map fixing `0`. -/
def coef2 (h : ℂ → ℂ) : ℂ := deriv (dslope h 0) 0

theorem eq_mul_dslope_zero {R : ℂ → ℂ} (h0 : R 0 = 0) (z : ℂ) : R z = z * dslope R 0 z := by
  have := sub_smul_dslope R 0 z
  rw [sub_zero, smul_eq_mul, h0, sub_zero] at this
  exact this.symm

theorem differentiableAt_dslope {R : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hR : DifferentiableOn ℂ R U) : DifferentiableAt ℂ (dslope R 0) 0 := by
  obtain ⟨V, hVU, hV, h0⟩ := _root_.mem_nhds_iff.1 hU
  exact ((Complex.differentiableOn_dslope (hV.mem_nhds h0)).2 (hR.mono hVU)).differentiableAt
    (hV.mem_nhds h0)

theorem dslope_eventuallyEq {h m : ℂ → ℂ} (hm : DifferentiableAt ℂ m 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), h z = z * m z) : dslope h 0 =ᶠ[𝓝 0] m := by
  have h0 : h 0 = 0 := by simpa using heq.self_of_nhds
  have hd : HasDerivAt h (m 0) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).mul hm.hasDerivAt
    simp only [id, one_mul, zero_mul, add_zero] at this
    exact this.congr_of_eventuallyEq heq
  filter_upwards [heq] with z hz
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, hd.deriv]
  · rw [dslope_of_ne _ hz0, slope_def_field, hz, h0, sub_zero, sub_zero,
      mul_div_cancel_left₀ _ hz0]

theorem coef2_of_eventuallyEq {h m : ℂ → ℂ} (hm : DifferentiableAt ℂ m 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), h z = z * m z) : coef2 h = deriv m 0 :=
  (dslope_eventuallyEq hm heq).deriv_eq

theorem coef2_id : coef2 id = 0 := by
  rw [coef2_of_eventuallyEq (m := fun _ => 1) (differentiableAt_const _)
    (Eventually.of_forall fun z => by simp)]
  exact deriv_const _ _

/-- **The second coefficient of a composition.** -/
theorem coef2_comp {φ R : ℂ → ℂ} {U V : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) (hV : V ∈ 𝓝 (0 : ℂ))
    (hφ : DifferentiableOn ℂ φ U) (hR : DifferentiableOn ℂ R V) (hφ0 : φ 0 = 0) (hR0 : R 0 = 0)
    {h : ℂ → ℂ} (heq : ∀ᶠ z in 𝓝 (0 : ℂ), h z = R (φ z)) :
    coef2 h = coef2 φ * deriv R 0 + deriv φ 0 ^ 2 * coef2 R := by
  have hdφ := differentiableAt_dslope hU hφ
  have hdR := differentiableAt_dslope hV hR
  have hφc : DifferentiableAt ℂ φ 0 := hφ.differentiableAt hU
  have hR' : HasDerivAt (dslope R 0) (coef2 R) (φ 0) := by rw [hφ0]; exact hdR.hasDerivAt
  have hm := hdφ.hasDerivAt.mul (hR'.comp 0 hφc.hasDerivAt)
  rw [coef2_of_eventuallyEq hm.differentiableAt (heq.mono fun z hz => by
    have e1 := eq_mul_dslope_zero hR0 (φ z)
    have e2 := eq_mul_dslope_zero hφ0 z
    have : φ z * dslope R 0 (φ z) = (z * dslope φ 0 z) * dslope R 0 (φ z) := by rw [← e2]
    rw [hz, e1, this, mul_assoc]; rfl), hm.deriv]
  simp only [Function.comp_apply, hφ0, dslope_same]
  unfold coef2; ring

section Ray

variable {e : PlaneRay} {s : ℝ}

theorem deriv_denQ_eq (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    deriv (denQ e s) 0 = (Real.exp s : ℂ) * coef2 (recipChart (e.inv s)) :=
  ((differentiableAt_dslope (ball_mem_nhds 0 one_pos)
    (differentiableOn_recipChart hf (zero_mem_trace e s))).hasDerivAt.const_mul _).deriv

/-- **The coefficient `k_s` is the second coefficient of `cInv_s`, scaled.** -/
theorem kCoef_eq (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    kCoef e s = (Real.exp (-s) : ℂ) * coef2 (cInv e s) := by
  have h0 := zero_mem_trace e s
  have hg := differentiableOn_recipChart hf h0
  have hmem : recipChart (e.inv s) '' ball 0 1 ∈ 𝓝 (0 : ℂ) :=
    (isOpen_recipImage hf).mem_nhds ⟨0, mem_ball_self one_pos, recipChart_zero hf⟩
  have hc := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hg
    (injOn_recipChart hf h0) (cInv_spec hf)
  have h := coef2_comp (h := id) (ball_mem_nhds 0 one_pos) hmem hg hc (recipChart_zero hf)
    (cInv_zero hf) (eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz =>
      (cInv_spec hf z hz).symm)
  rw [coef2_id, deriv_cInv_zero hf, show deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ)
    from deriv_chartRecip hf] at h
  rw [kCoef, deriv_denQ_eq hf]
  have e1 : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := exp_mul_exp_neg s
  linear_combination (Real.exp s : ℂ) * h + ((Real.exp (-s) : ℂ) * coef2 (cInv e s)) * e1

end Ray

/-- **The coefficient along a generated ray.** -/
theorem kCoef_add {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : a.atTip s) (ht : a.atTip (s + t))
    (hstep : a.step s t) :
    kCoef a (s + t) = kCoef a s + (Real.exp (s - t) : ℂ) * coef2 (radialMap (a.inward s).W t) := by
  set W := (a.inward s).W with hWdef
  have h0 := zero_mem_trace a s
  have hK : a.trace s ⊆ a.trace (s + t) := trace_mono a (by linarith [t.coe_nonneg])
  have hdom := cmpDom_eq_radialDomain hs hstep
  have hV : IsOpen (radialDomain W t) := hdom ▸ isOpen_cmpDom hs.1 ht.1 hK h0
  have hV0 : (0 : ℂ) ∈ radialDomain W t := hdom ▸ zero_mem_cmpDom hs.1 ht.1 hK h0
  have hΦ := isConformalBijection_cmpMap hs.1 ht.1 hK h0
  have hR : DifferentiableOn ℂ (radialMap W t) (radialDomain W t) := by
    have h1 := hΦ.1
    rw [hdom] at h1
    exact h1.congr fun w hw => (cmpMap_eq_radialMap ht hstep hw).symm
  have hRd : deriv (radialMap W t) 0 = (Real.exp (t : ℝ) : ℂ) := hstep.1.2.2.2.2.1
  have hg := differentiableOn_recipChart hs.1 h0
  have himg := isOpen_recipImage hs.1
  have hmem : recipChart (a.inv s) '' ball 0 1 ∈ 𝓝 (0 : ℂ) :=
    himg.mem_nhds ⟨0, mem_ball_self one_pos, recipChart_zero hs.1⟩
  have hc := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hg
    (injOn_recipChart hs.1 h0) (cInv_spec hs.1)
  have hcc : ContinuousAt (cInv a s) 0 := (hc.differentiableAt hmem).continuousAt
  have hpre : cInv a s ⁻¹' radialDomain W t ∈ 𝓝 (0 : ℂ) :=
    hcc.preimage_mem_nhds (by rw [cInv_zero hs.1]; exact hV.mem_nhds hV0)
  have heq : ∀ᶠ z in 𝓝 (0 : ℂ), cInv a (s + t) z = radialMap W t (cInv a s z) := by
    filter_upwards [hmem, hpre] with z hz hzV
    have hrz : recipChart (a.inv s) (cInv a s z) = z :=
      SmallGammaGeodesics.CC.apply_leftInv (cInv_spec hs.1) hz
    have := cmpMap_eq_radialMap ht hstep hzV
    rw [← this]
    show cInv a (s + t) z = cInv a (s + t) (recipChart (a.inv s) (cInv a s z))
    rw [hrz]
  have h := coef2_comp hmem (hV.mem_nhds hV0) hc hR (cInv_zero hs.1) (radialMap_zero W t) heq
  rw [hRd, deriv_cInv_zero hs.1] at h
  rw [kCoef_eq ht.1, kCoef_eq hs.1, h]
  have e1 : ((Real.exp (-(s + t)) : ℝ) : ℂ) = (Real.exp (-s) : ℂ) * (Real.exp (-(t : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  have e2 : ((Real.exp (s - t) : ℝ) : ℂ) = (Real.exp s : ℂ) * (Real.exp (-(t : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  have e3 : (Real.exp (t : ℝ) : ℂ) * (Real.exp (-(t : ℝ)) : ℂ) = 1 := exp_mul_exp_neg t
  have e4 : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := exp_mul_exp_neg s
  rw [e1, e2]
  linear_combination ((Real.exp (-s) : ℂ) * coef2 (cInv a s)) * e3 +
    ((Real.exp s : ℂ) * (Real.exp (-(t : ℝ)) : ℂ) * coef2 (radialMap W t)) * e4

end IGBlueprint.Lib.N21_3
