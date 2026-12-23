import IGBlueprint.Lib.N51_3FinDefs

/-!
# Node 49.4: the statement, and the steps

Truth: the statement is true as typed. Of the listed open inputs only 35.3 and 51.3 are used, and of 51.3 only its first clause (a filling
which tours the boundary). 42.2, 48.3 and 51.1 are not needed: the visits of the boundary come from IG I (criterion for the visit of a boundary
point, `BR6Proof.ae_visit_of_conditions`), the birth times from plane topology (`N49_3Fin.splitLaw_of`), and the
cuts to the interior targets from 35.3 (`N51_1Fin.Tre.cut_ae`).

The steps.
* `VisitStep`: the chord of a filling word visits every boundary point.
* `TargetStep`: the branch to a boundary point is the chord up to its first visit (the last clause of 49.4).
* `ChordStep`: a filling which tours the boundary has the blocks of the swallowed disks, in the order of the chord.
* `OneStep` (deterministic): the insertions determine the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (targetBranch boundaryTree FillingGraph chordInsertions jordanFilling insertsInChord insertedFill tourInsertions toursBoundary treeFill)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.BoundaryTree (decodes)
export IGBlueprint.Fusion (inserted)

/-- **49.4**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.filling K),
    insertsInChord K w (insertedFill K w) ∧
    (∀ G, insertsInChord K w G → G =ᵐ[w.field K] insertedFill K w) ∧
    (∀ v ∈ frontier half, ∀ᵐ g ∂w.field K,
      targetBranch K w v g = (graphPath K w g).through {v})

/-- **The chord visits every boundary point.** -/
def VisitStep : Prop := ∀ K w, narrow K → w.filling K → ∀ᵐ g ∂w.field K, frontier half ⊆ (graphPath K w g).trace

/-- **The branch to a boundary point is the chord up to its first visit.** -/
def TargetStep : Prop := Open35_3 → ∀ K w, narrow K → w.filling K → ∀ v ∈ frontier half, ∀ᵐ g ∂w.field K,
  targetBranch K w v g = (graphPath K w g).through {v}

/-- **The blocks of the swallowed disks are inserted into the chord.** -/
def ChordStep : Prop := Open35_3 → ∀ K w G e z, narrow K → w.filling K → FillingGraph K w G → BoundaryList.good e → inHalf z →
  (∀ᵐ g ∂w.field K, tourInsertions K w g e z (G g)) → ∀ᵐ g ∂w.field K, chordInsertions K w g z (G g)

/-- **The insertions determine the curve.** -/
def OneStep : Prop := ∀ K w g z X X', inHalf z → chordInsertions K w g z X → chordInsertions K w g z X' →
  X.denseVisits z → X'.denseVisits z → X = X'

/-- What is used of 51.3: a filling which tours the boundary. -/
def Tour : Prop := ∀ K w, narrow K → w.twoEnded K → ∃ G, toursBoundary K w G

theorem tour_of (h : N51_3Fin.Statement) : Tour := fun K w hK hw => ⟨_, (h K w hK hw).1⟩

theorem filling_twoEnded {K : ℝ} {w : Word} (_hK : narrow K) (hw : w.filling K) : w.twoEnded K :=
  ⟨hw.1, fun e r hr => (hw.2 e r hr).trans_lt (by unfold crit avoid; linarith)⟩

theorem filling_branching {K : ℝ} {w : Word} (hK : narrow K) (hw : w.filling K) : w.branching K :=
  ⟨hw.1, fun e r hr => (hw.2 e r hr).trans_lt (by unfold crit; linarith [hK.1])⟩

/-- A good list and an injective dense list exist. -/
def Lists : Prop := (∃ e : BoundaryList, e.good) ∧ ∃ z : SeedList, inHalf z

/-- **49.4 from the steps.** -/
theorem statement_of (hL : Lists) (h2 : TargetStep) (h3 : ChordStep) (h4 : OneStep) (h35 : Open35_3) (h51 : Tour) : Statement := by
  intro K w hK hw
  obtain ⟨⟨e, he⟩, z, hz⟩ := hL
  obtain ⟨G, hG⟩ := h51 K w hK (filling_twoEnded hK hw)
  have h : insertsInChord K w (insertedFill K w) := Classical.epsilon_spec (p := insertsInChord K w)
    ⟨G, hG.1, fun z hz => h3 h35 K w G e z hK hw hG.1.1 he hz (hG.2 e he z hz)⟩
  refine ⟨h, fun G' hG' => ?_, h2 h35 K w hK hw⟩
  filter_upwards [hG'.2 z hz, h.2 z hz, hG'.1.1.2.2.2.2 z hz, h.1.1.2.2.2.2 z hz] with g g1 g2 g3 g4
  exact h4 K w g z _ _ hz g1 g2 g3 g4

end IGBlueprint.Lib.N49_4Fin
