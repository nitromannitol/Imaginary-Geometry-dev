import IGBlueprint.Lib.N3_2RandomHeightDensity
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open scoped Classical
open InteractingSLE QuantumZipper InteractingSLE.ZhanGT4

/-- A genuine separated original target force equals its mapping-out
read everywhere before the protected stop. The remote derivative is
the original force-gap variational integral. -/
theorem original_force_read_before_stop {w v : ℝ≥0→ℝ} {ζ : ℝ≥0∞} {p : ℝ}
    (hw : ContinuousOn w {t | (t:ℝ≥0∞)<ζ}) (hv : ContinuousOn v {t | (t:ℝ≥0∞)<ζ})
    (heq : ∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ→v t=p+∫ u in (0:ℝ)..t,2/(v u.toNNReal-w u.toNNReal))
    {S : ℝ≥0} (hS : (S:ℝ≥0∞)<ζ) (hsep : ∀ t≤S,v t≠w t) :
    let W := A1Ref.stopDrv (Strip.extPath w) S
    (∀ t∈Icc (0:ℝ) S,originalTargetRead W p t=Strip.extPath v t) ∧
    ∀ t∈Icc (0:ℝ) S,(deriv (fwdMap W t) p).re=
      Real.exp (-∫ u in (0:ℝ)..t,2/(v u.toNNReal-w u.toNNReal)^2) := by
  intro W
  have hc := A1Ref.continuous_stopDrv (A1Ref.continuousOn_extPath_Icc hw
    (by rw [ENNReal.ofReal_coe_nnreal];exact hS)) S.coe_nonneg
  have hsol := A1G3Calc.isForwardSol_of_force hv heq hS hsep hc.continuousOn (A1Ref.stopDrv_eqOn _ _)
  refine ⟨?_,?_⟩
  · intro t ht
    unfold originalTargetRead
    rw [fwdMap_eq_of_isForwardSol hc hsol ht]
    simp
  · intro t ht
    have ht' : t.toNNReal≤S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have hh := A1Asm.re_deriv_fwdMap_stopDrv_eq hw hv heq hS hsep ht'
    rw [Real.coe_toNNReal t ht.1] at hh
    exact hh

/-- The physical derivative-factor read at a measurable random
time, with the original progressive force and driver as inputs.
It is Borel even though the force-gap expression might be singular
outside its protected lifetime. -/
theorem measurable_random_force_variation {Ω : Type*} [MeasurableSpace Ω]
    {w v : ℝ≥0→Ω→ℝ} {t : Ω→ℝ} (ht : Measurable t) (ht0 : ∀ ω,0≤t ω)
    (hw : Measurable (Function.uncurry w)) (hv : Measurable (Function.uncurry v)) :
    Measurable (fun ω=>Real.exp (-∫ u in (0:ℝ)..t ω,2/(v u.toNNReal ω-w u.toNNReal ω)^2)) := by
  let F (p : Ω×ℝ) := 2/(v p.2.toNNReal p.1-w p.2.toNNReal p.1)^2
  have hpair : Measurable (fun p : Ω×ℝ=>(p.2.toNNReal,p.1)) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  have hF : Measurable F := measurable_const.div (((hv.comp hpair).sub (hw.comp hpair)).pow_const 2)
  let G (p : Ω×ℝ) := if p.2∈Ioc 0 (t p.1) then F p else 0
  have hG : Measurable G := hF.indicator
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (ht.comp measurable_fst)))
  have hI : Measurable (fun ω=>∫ u, G (ω,u)) :=
    InteractingSLE.Coupling.measurable_integral_param hG
  have he : (fun ω=>∫ u in (0:ℝ)..t ω,2/(v u.toNNReal ω-w u.toNNReal ω)^2)=(fun ω=>∫ u,G (ω,u)) := by
    funext ω
    rw [intervalIntegral.integral_of_le (ht0 ω)]
    exact (integral_indicator measurableSet_Ioc).symm
  rw [he]
  exact Real.measurable_exp.comp hI.neg

end IGBlueprint.Lib.N3_2
