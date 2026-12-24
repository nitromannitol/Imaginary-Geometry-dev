import IGBlueprint.Lib.N77_5RlvStb
import IGBlueprint.Lib.N77_5RlvPrd
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5FinFstAll

/-!
# 77.5 at real levels: the three statements

`retained_real`, `stubs_real`, `support_real`: the statements `retained_measurable`, `stubs_ae`, `pair_support_ae` of the other group with their words written out. They
hold at every real level, not only at almost every one. This file does not import their statement file; `N77_5Rlv` gives their exact words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5Rlv

variable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
include hp hP

/-- **The retained pair is measurable** at real levels. -/
theorem retained_real (s t : ℝ) : NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P ∧
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) (P.restrict {x | singleEnds x.1 s t}) :=
  ⟨singleEnds_meas p hp P hP s t, (retained_meas p hp P hP s t).restrict⟩

/-- **The paths keep the stubs, and the stubs are apart**, at real levels at most `-3`. -/
theorem stubs_real {s t : ℝ} (hs : s ≤ -3) (ht : t ≤ -3) : ∀ᵐ x ∂P.restrict {x | singleEnds x.1 s t},
    keepsStubs (retainedPair x.1 s t).1 (stubD (retainedPair x.1 s t)) (retainedPair x.1 s t).2.2 x ∧
      Disjoint (innerFill (retainedPair x.1 s t).1) (outerFill (stubD (retainedPair x.1 s t))) := by
  filter_upwards [kept_ae p hp P hP s t, ae_restrict_mem₀ (singleEnds_meas p hp P hP s t),
    ae_restrict_of_ae (geometry_ae p hp P hP)] with x h1 h2 h3
  exact ⟨h1, stubs_apart hs ht x.1 h3.2.1 h3.2.2 h2⟩

/-- **The support of the pair given the retained pair**, at real levels. -/
theorem support_real (s t : ℝ) (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Disjoint (innerFill w.1) (outerFill (stubD w)) → pairSupport (K w) w.1 (stubD w) w.2.2 p := by
  have : IsProbabilityMeasure P := hP.1
  have hW := retained_meas p hp P hP s t
  have hT := singleEnds_meas p hp P hP s t
  have hg := (geometry_ae p hp P hP).mono fun x hx => hx.2
  have hkeep := N77_5FinPrd.ae_fibre hW.restrict hK (Q := fun w x => keepsStubs w.1 (stubD w) w.2.2 x) (kept_ae p hp P hP s t)
  filter_upwards [N77_5Second.support_second p hp P hP (fun A => retainedPair A s t) {A | singleEnds A s t} hW hT K hK,
    N77_5FinFst.support_first p hp P hP s t hg hW hT K hK, goal_real p hp P hP s t hW hT K hK hkeep] with w h2 h1 h3 hd
  obtain ⟨M, hM, hR⟩ := h2
  exact ⟨h1, ⟨M, hM, hR.mono fun X hX Y hY => hX Y hY.2.2.2.2.2.2.2⟩, h3 hd⟩

end IGBlueprint.Lib.N77_5Rlv
