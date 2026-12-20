import IGBlueprint.Lib.N62_4ProbeLawBase

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 N7_1N

theorem measurable_physicalProbe_fixed (k : ℝ) (w : Word) (x : ℝ) :
    Measurable (fun p : Curve × HField => physicalProbe k w x p.2) :=
  by
    have hm : Measurable (fun h : HField => physicalProbe k w x h) := by
      change Measurable ((fun p : (Word × ℝ) × HField=>physicalProbe k p.1.1 p.1.2 p.2) ∘ Prod.mk (w,x))
      exact (measurable_physicalProbe k).comp measurable_prodMk_left
    exact hm.comp (measurable_snd : Measurable (Prod.snd : Curve × HField → HField))

/-- The physical probe is a boundary line on the original joint holder
probability space. -/
theorem paired_probeLine {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (x : ℝ) :
    BoundaryLine k (N7_1H.stepsOf k w) x 0 (paired k w) Prod.snd
      (fun p=>physicalProbe k w x p.2) := by
  haveI : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk.1 hw
  obtain ⟨B,hB⟩ := N6_3Line.exists_boundaryLine (b := N7_1H.stepsOf k w)
    (P := paired k w) (h := Prod.snd) hk.1 (N7_1H.stepsOf_valid k w) x 0
    (gff_paired_steps hk.1 hw)
  have hPath := paired_centered_pathOf (B := B) hk hw x hB
  have hBe : B=ᵐ[paired k w] (fun p=>physicalProbe k w x p.2) :=
    physical_graph_eq (B := B) hk hw x hPath
  exact boundaryLine_ae_replace hB (measurable_physicalProbe_fixed k w x).aemeasurable hBe

/-- The actual holder and physical common-field probe are boundary
lines on the original joint probability space. -/
theorem paired_boundaryLines {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ordered) (x : ℝ) :
    BoundaryLine k (N7_1H.stepsOf k w) 0 0 (paired k w) Prod.snd Prod.fst ∧
    BoundaryLine k (N7_1H.stepsOf k w) x 0 (paired k w) Prod.snd (fun p=>physicalProbe k w x p.2) :=
  ⟨paired_holderLine hk hw,paired_probeLine hk hw x⟩

end IGBlueprint.Lib.N62_4
