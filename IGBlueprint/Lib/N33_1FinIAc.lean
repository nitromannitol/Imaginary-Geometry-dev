import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Node 33.1: the argument of a moving point seen from a moving force point

The force point is an integral with an integrable speed, which may be infinite on a null set. The argument is then
still the integral of its almost everywhere derivative (`arg_flow`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Interval

namespace IGBlueprint.Lib.N33_1Fin

/-- The argument is Lipschitz on a compact piece of the half-plane. -/
theorem arg_lipschitz {A : Set ℂ} (hA : IsCompact A) (hH : ∀ z ∈ A, 0 < z.im) :
    ∃ L : ℝ≥0, LipschitzOnWith L Complex.arg A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
  set K : Set ℂ := Metric.closedBall 0 R ∩ {z : ℂ | a.im ≤ z.im}
  have hKc : IsCompact K := (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKv : Convex ℝ K := (convex_closedBall 0 R).inter (convex_halfSpace_im_ge a.im)
  have hAK : A ⊆ K := fun z hz => ⟨hR hz, hmin hz⟩
  have h2 : ContDiffOn ℝ 1 (fun z : ℂ => (Complex.log z).im) K := fun z hz => by
    have h1 : 0 < z.im := (hH a ha).trans_le hz.2
    have h3 : ContDiffAt ℂ 1 Complex.log z := Complex.contDiffAt_log (Or.inr h1.ne')
    exact (Complex.imCLM.contDiff.contDiffAt.comp z (h3.restrict_scalars ℝ)).contDiffWithinAt
  obtain ⟨L, hL⟩ := h2.exists_lipschitzOnWith (by norm_num) hKv hKc
  exact ⟨L, fun x hx y hy => by simpa only [Complex.log_im] using hL (hAK hx) (hAK hy)⟩

/-- **The argument between a moving point and a force point.** -/
theorem arg_flow {p p' : ℝ → ℂ} {V v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p' t) (Icc 0 T) t) (hc : ContinuousOn p' (Icc 0 T))
    (him : ∀ t ∈ Icc 0 T, 0 < (p t).im) (hv : IntervalIntegrable v volume 0 T)
    (hV : ∀ t ∈ Icc 0 T, V t = V 0 + ∫ r in (0 : ℝ)..t, v r) :
    IntervalIntegrable (fun r => ((p' r - v r) / (p r - V r)).im) volume 0 T ∧
    ∀ t ∈ Icc 0 T, (p t - V t).arg = (p 0 - V 0).arg + ∫ r in (0 : ℝ)..t, ((p' r - v r) / (p r - V r)).im := by
  have hu : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  -- the moving difference is absolutely continuous
  have hVac : AbsolutelyContinuousOnInterval V 0 T := by
    have h1 : AbsolutelyContinuousOnInterval (fun x => ∫ r in (0 : ℝ)..x, v r) 0 T :=
      hv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => V 0) 0 T :=
      (LipschitzWith.const (V 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact (h2.add h1).congr fun t ht => (hV t (hu ▸ ht)).symm
  have hpac : AbsolutelyContinuousOnInterval p 0 T := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩)
    have h1 : LipschitzOnWith ⟨C, hC0⟩ p (Icc 0 T) :=
      (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hp fun t ht => hC t ht
    rw [← hu] at h1
    exact h1.absolutelyContinuousOnInterval
  have hd : AbsolutelyContinuousOnInterval (fun t => p t - (V t : ℂ)) 0 T :=
    hpac.sub (Complex.isometry_ofReal.lipschitzWith.comp_absolutelyContinuousOnInterval hVac)
  have hK : IsCompact ((fun t => p t - (V t : ℂ)) '' Icc 0 T) := by
    have := hd.continuousOn
    rw [hu] at this
    exact isCompact_Icc.image_of_continuousOn this
  obtain ⟨L, hL⟩ := arg_lipschitz hK (by
    rintro _ ⟨t, ht, rfl⟩
    have := him t ht
    simpa using this)
  have hF : AbsolutelyContinuousOnInterval (fun t => (p t - (V t : ℂ)).arg) 0 T :=
    hL.comp_absolutelyContinuousOnInterval (fun t ht => ⟨t, hu ▸ ht, rfl⟩) hd
  -- its derivative
  have hder : ∀ᵐ x, x ∈ Ι (0 : ℝ) T → deriv (fun t => (p t - (V t : ℂ)).arg) x =
      ((p' x - v x) / (p x - V x)).im := by
    have hne : ∀ᵐ x : ℝ, x ≠ T := by
      rw [ae_iff]; simp
    filter_upwards [hv.ae_hasDerivAt_integral, hne] with x h1 h2 hx
    rw [uIoc_of_le hT] at hx
    have hxI : x ∈ Icc 0 T := ⟨hx.1.le, hx.2⟩
    have hN : Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 h2)
    have h3 : HasDerivAt V (v x) x := by
      have h4 := (h1 (hu ▸ hxI) 0 (hu ▸ ⟨le_rfl, hT⟩)).const_add (V 0)
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hN] with t ht using hV t ht
    have h5 := ((hp x hxI).hasDerivAt hN).sub h3.ofReal_comp
    have h6 : p x - (V x : ℂ) ∈ Complex.slitPlane := Or.inr (by have := (him x hxI).ne'; simpa using this)
    have h7 := h5.clog_real h6
    have h8 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h7
    have h9 : HasDerivAt (fun t => (p t - (V t : ℂ)).arg) ((p' x - v x) / (p x - V x)).im x := by
      refine (h8.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv rfl
      show _ = (Complex.log _).im
      rw [Complex.log_im]; rfl
    exact h9.deriv
  refine ⟨hF.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hder), fun t ht => ?_⟩
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [hu, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have h1 := (hF.mono hsub).integral_deriv_eq_sub
  have h2 : ∫ r in (0 : ℝ)..t, deriv (fun t => (p t - (V t : ℂ)).arg) r =
      ∫ r in (0 : ℝ)..t, ((p' r - v r) / (p r - V r)).im := by
    refine intervalIntegral.integral_congr_ae (hder.mono fun x hx hxt => hx ?_)
    rw [uIoc_of_le ht.1] at hxt
    rw [uIoc_of_le hT]
    exact ⟨hxt.1, hxt.2.trans ht.2⟩
  rw [← h2, h1]; ring

end IGBlueprint.Lib.N33_1Fin
