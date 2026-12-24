import IGBlueprint.Lib.N78_MokTxt
import IGBlueprint.Lib.N80_4FinSel
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.GaMeasurable79

/-!
# Node 78.1, one cut: the assembly of `flow_kernel`

`flow_kernel_of`: `JoinStep`, `CodeStep` and `FieldStep` give `flow_kernel` in the words of the statement. The law is chosen measurably by the
selection theorem of Jankov and von Neumann in the standard Borel space of the probability laws on curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

/-- **A measurable choice of a probability law** in a relation which is a projection of a Borel set. -/
theorem exists_law {X Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {Q : X × ProbabilityMeasure Z → Prop} (hQ : Ana Q) (σ : Measure X) [IsFiniteMeasure σ] :
    ∃ κ : X → ProbabilityMeasure Z, Measurable κ ∧ ∀ᵐ x ∂σ, (∃ ν, Q (x, ν)) → Q (x, κ x) := by
  have : StandardBorelSpace (ProbabilityMeasure Z) := InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  have : Nonempty (ProbabilityMeasure Z) := ⟨⟨Measure.dirac (Classical.arbitrary Z), inferInstance⟩⟩
  obtain ⟨Y, i1, i2, B, hB, hP⟩ := hQ
  let _i := upgradeStandardBorel X
  let _j := upgradeStandardBorel (ProbabilityMeasure Z)
  have h1 : AnalyticSet {z : X × ProbabilityMeasure Z | Q z} := by
    have e : {z : X × ProbabilityMeasure Z | Q z} = Prod.fst '' {w : (X × ProbabilityMeasure Z) × Y | B w} := by
      ext z
      constructor
      · intro h
        obtain ⟨y, hy⟩ := (hP z).1 h
        exact ⟨(z, y), hy, rfl⟩
      · rintro ⟨⟨z', y⟩, hy, rfl⟩
        exact (hP z').2 ⟨y, hy⟩
    rw [e]
    exact (measurableSet_setOfPred.2 hB).analyticSet_image measurable_fst
  obtain ⟨G, hG, h2⟩ := N29_12Fin.exists_selection h1 σ
  exact ⟨G, hG, h2⟩

/-- **The assembly**, in the words of `flow_kernel`. -/
theorem flow_kernel_of (hJ : JoinStep) (hC : CodeStep) (hF : FieldStep) (p : PairParameters) (hp : p.good) (j : Bool)
    (σ : Measure (AnnularCut × Curve)) [IsFiniteMeasure σ] :
    ∃ κ : AnnularCut × Curve → Measure Curve,
      (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ σ ∧
        ∀ᵐ w ∂σ, E3.CutHeld p j w → E3.FlowPart w.1 p w.2 (!j) (κ w) := by
  have hB : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have hA : StandardBorelSpace AnnularCut := inferInstance
  have hN : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨Q, hQ, hQ'⟩ := hC p hp j
  obtain ⟨κ, hκ, h1⟩ := exists_law hQ σ
  refine ⟨fun w => κ w, fun w => (κ w).2, (measurable_subtype_coe.comp hκ).aemeasurable, ?_⟩
  filter_upwards [h1] with w h2 hw
  obtain ⟨ν, hν, h3⟩ := hJ p hp j w hw
  exact hF p hp j w hw _ (κ w).2 ((hQ' w hw _).1 (h2 ⟨⟨ν, hν⟩, (hQ' w hw ⟨ν, hν⟩).2 h3⟩))

end IGBlueprint.Lib.N78_Mok
