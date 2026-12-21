import IGBlueprint.Lib.N42_1LaunchClosedLaw
import IGBlueprint.Lib.N42_1GivenChar
import IGBlueprint.Lib.N42_1ActiveAnnounced
import IGBlueprint.Lib.N42_1RegularDriver
import IGBlueprint.Lib.N42_1RecordField
import IGBlueprint.Lib.N42_1Origin
import IGBlueprint.Lib.N42_1StoppedRecord
import IGBlueprint.Lib.N5_3MarkedWordKernel

/-! The actual active field after a finite closed flow stop is a Gaussian
field with its literal restarted indexed word. The history includes the
same full stopped trace and both event flags as the ambient field law. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

/-- Read the exact retained labelled force word. -/
def wordRead (w : Word) (e : Event) : Word :=
  N42_1WordReads.rewordC (stage e) w (stage e).life.toNNReal

theorem measurable_wordRead (w : Word) : Measurable (wordRead w) :=
  N42_1WordReads.measurable_rewordC.comp ((measurable_stage.prodMk
    (ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp measurable_stage))).prodMk measurable_const)

/-- The Gaussian characteristic of the actual indexed word agrees with
the one from a boundary word carrying its exact harmonic extension. -/
theorem word_character (k : ℝ) (w : Word) (c : BoundaryWord)
    (hmean : EqOn (w.mean k) c.mean H) (φ : HTest) :
    (∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂w.field k) = gaussCF c φ := by
  have hm := N4_1.mean_spec' k w
  have hi : LocallyIntegrableOn (w.mean k) (points hWin) :=
    ContinuousOn.locallyIntegrableOn hm.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hg := N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U := hWin) subset_rfl) hi
  haveI : IsProbabilityMeasure (gffLaw hWin (w.mean k)) := hg.1
  unfold Word.field
  have hc := integral_cexp_of_isZBGFFProcess hg.2.2 φ
  simp only [id_eq] at hc
  rw [hc,gaussCF,BoundaryWord.integral_mul_eq_of_eqOn hmean φ]
  push_cast
  ring

/-- A Borel probability kernel agreeing with the exact restarted word law
at every ordered retained code. -/
theorem exists_word_kernel (q : ℝ) (hq : 0<q) (w : Word) :
    ∃ K : Kernel Event HField, IsMarkovKernel K ∧
      ∀ e : Event, (wordRead w e).ordered → K e=(wordRead w e).field q := by
  obtain ⟨L,hL,hLe⟩ := N5_3.exists_word_field_kernel q hq
  have hPr : MeasurableSet {e : Event | IsProbabilityMeasure (L (wordRead w e))} := by
    have he : {e : Event | IsProbabilityMeasure (L (wordRead w e))} = {e | L (wordRead w e) univ=1} := by
      ext e
      exact ⟨fun h=>h.measure_univ,fun h=>⟨h⟩⟩
    rw [he]
    exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp (hL.comp (measurable_wordRead w))) measurable_const
  let K : Kernel Event HField := ⟨fun e => if IsProbabilityMeasure (L (wordRead w e))
    then L (wordRead w e) else Measure.dirac 0,
    Measurable.ite hPr (hL.comp (measurable_wordRead w)) measurable_const⟩
  have hK : IsMarkovKernel K := ⟨fun e=>by
    change IsProbabilityMeasure (if IsProbabilityMeasure (L (wordRead w e)) then L (wordRead w e) else Measure.dirac 0)
    split_ifs with h
    · exact h
    · infer_instance⟩
  refine ⟨K,hK,fun e ho=>?_⟩
  have hP : IsProbabilityMeasure ((wordRead w e).field q) := by
    rw [← N4_1.coupled_snd' hq ho]
    haveI := N2_3KK.isProbabilityMeasure_coupled hq ho
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  change (if IsProbabilityMeasure (L (wordRead w e)) then L (wordRead w e) else Measure.dirac 0)=_
  rw [hLe _ ho,if_pos hP]



theorem measurableSet_ordered_wordRead (w : Word) : MeasurableSet {e : Event | (wordRead w e).ordered} := by
  let D := N2_3KK.encN w.left.length w.right.length ∘ wordRead w
  have hD := (N2_3KK.measurable_encN w.left.length w.right.length).comp (measurable_wordRead w)
  have he : {e : Event | (wordRead w e).ordered} =
      D ⁻¹' {v : InteractingSLE.Exist.Staged.WordData w.left.length w.right.length |
        IsOrderedForceWord v.1.1 v.1.2} := by
    ext e
    let v := wordRead w e
    have hL : v.left.length=w.left.length := List.length_ofFn
    have hR : v.right.length=w.right.length := List.length_ofFn
    change v.ordered ↔ IsOrderedForceWord (N2_3KK.encN w.left.length w.right.length v).1.1
      (N2_3KK.encN w.left.length w.right.length v).1.2
    rw [←hL,←hR,N2_3KK.encN_self]
    rfl
  rw [he]
  exact hD (InteractingSLE.Exist.Param12.measurableSet_isOrderedForceWord _ _)

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.wordRead
#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.measurable_wordRead
#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.word_character
#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.exists_word_kernel
#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.measurableSet_ordered_wordRead
