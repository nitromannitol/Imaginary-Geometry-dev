import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ClopenBox

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N21_1Pair

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Reading probabilities on all clopen sets is a countable Borel code
for probability measures on a compact metrizable zero-dimensional space. -/
def clopenLawCode (μ : ProbabilityMeasure X) : Clopens X → ℝ≥0 := fun S => μ S

theorem clopenLawCode_measurable : Measurable (clopenLawCode (X := X)) := by
  apply Measurable.of_eval
  intro S
  have h := (Measure.measurable_coe S.2.1.measurableSet).comp
    (measurable_subtype_coe : Measurable (fun μ : ProbabilityMeasure X => (μ : Measure X)))
  have he : (fun μ : ProbabilityMeasure X => μ (S : Set X)) =
      fun μ => ((μ : Measure X) S).toNNReal := by
    funext μ
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.toNNReal_coe]
  rw [he]
  exact ENNReal.measurable_toNNReal.comp h

theorem clopenLawCode_continuous [HasOuterApproxClosed X] : Continuous (clopenLawCode (X := X)) := by
  apply continuous_pi
  intro S
  apply continuous_iff_continuousAt.2
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id S.2

theorem clopenLaw_generate : (inferInstance : MeasurableSpace X) =
    MeasurableSpace.generateFrom {S : Set X | IsClopen S} := by
  rw [BorelSpace.measurable_eq]
  exact (isTopologicalBasis_isClopen (X := X)).borel_eq_generateFrom

theorem clopenLaw_pi : IsPiSystem {S : Set X | IsClopen S} := fun _ hS _ hT _ => hS.inter hT

theorem clopenLawCode_injective : Function.Injective (clopenLawCode (X := X)) := by
  intro μ ν h
  apply Subtype.ext
  apply Measure.ext_of_generateFrom_of_iUnion {S : Set X | IsClopen S} (fun _ => univ)
    clopenLaw_generate clopenLaw_pi (by simp) (fun _ => isClopen_univ) (fun _ => measure_ne_top _ _)
  intro S hS
  have he := congrFun h (⟨S,hS⟩ : Clopens X)
  exact (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ S).symm.trans
    ((congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) he).trans (ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure ν S))

/-- The image of the clopen probability code is closed, and decoding is
measurable by the probability measure monotone-class theorem. -/
theorem clopenLawCode_embedding [HasOuterApproxClosed X] : MeasurableEmbedding (clopenLawCode (X := X)) := by
  letI : Countable (Clopens X) := (Clopens.countable_iff_secondCountable (X := X)).2 inferInstance
  let f := clopenLawCode (X := X)
  have hi : Function.Injective f := clopenLawCode_injective
  have hc : Continuous f := clopenLawCode_continuous
  have hR : MeasurableSet (range f) := (hc.isClosedEmbedding hi).isClosed_range.measurableSet
  let e := Equiv.ofInjective f hi
  let g : range f → ProbabilityMeasure X := e.symm
  have hg : Measurable (fun c : range f => (g c : Measure X)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure clopenLaw_generate clopenLaw_pi
    intro S hS
    have he : (fun c : range f => (g c : Measure X) S) =
        fun c => ((c.1 (⟨S,hS⟩ : Clopens X)):ℝ≥0∞) := by
      funext c
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have h := congrFun (congrArg Subtype.val (e.apply_symm_apply c)) (⟨S,hS⟩ : Clopens X)
      exact congrArg (fun v : ℝ≥0 => (v:ℝ≥0∞)) h
    rw [he]
    exact measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply _).comp measurable_subtype_coe)
  exact MeasurableEmbedding.of_measurable_inverse_on_range clopenLawCode_measurable hR
    (hg.subtype_mk) e.symm_apply_apply

end IGBlueprint.Lib.N21_1Pair
