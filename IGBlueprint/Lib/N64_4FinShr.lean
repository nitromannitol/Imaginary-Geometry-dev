import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N60_1FinAsm

/-!
# Node 64.4: almost no boundary point goes to the boundary of the half-plane (`shoreStep`)

The part of the boundary of the cell on the line is null, because a given real point is not in the closure of the cell; the chart pulls it back to a null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_1Fin

theorem shoreStep : ShoreStep := by
  intro h35 K w u hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hnull := closure_null (P := w.field K) (C := fun g => Fusion.cell (fusedAt K w g u)) (fun g => cell_open _)
    (fun g => (cell_sub _).trans sdiff_subset) (fun q hq => cellMeas h35 K w hK hw u hu q hq) (point_off h35 hK hw hu)
  filter_upwards [N51_1Fin.markStep h35 K w hK hw u hu, hnull] with g hM hz
  set d := fusedAt K w g u with hd
  have hcell : Fusion.cell d ⊆ half := (cell_sub d).trans sdiff_subset
  have hE : Extended (Fusion.chart d) half (Fusion.cell d) := hM.2.1
  have hE0 : volume {x : ℝ | realPt x ∈ frontier (Fusion.cell d) ∩ frontier half} = 0 :=
    measure_mono_null (t := {x : ℝ | realPt x ∈ closure (Fusion.cell d)}) (fun x hx => frontier_subset_closure hx.1) hz
  refine measure_mono_null (fun x hx => ?_) (nestStep (Fusion.chart d) (Fusion.cell d) _ hE hcell
    (isClosed_frontier.inter isClosed_frontier).isCompact inter_subset_right hE0)
  have hx : Fusion.chart d (realPt x) ∉ half := hx
  have hcl : Fusion.chart d (realPt x) ∈ closure (Fusion.cell d) := by
    rw [← hE.1.2.2.1.image_eq]
    have h3 := frontier_subset_closure (N17_2Far.pt_real_mem x)
    exact ((hE.2 _ h3).mono subset_closure).mem_closure_image h3
  show _ ∈ frontier (Fusion.cell d) ∩ frontier half
  rw [N17_2Far.isOpen_half.frontier_eq, hE.1.2.1.1.frontier_eq]
  exact ⟨⟨hcl, fun h => hx (hcell h)⟩, closure_mono hcell hcl, hx⟩

end IGBlueprint.Lib.N64_4Fin
