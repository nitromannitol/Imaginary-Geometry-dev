import IGBlueprint.Lib.N28_3EntranceRanks
import IGBlueprint.S28GraphData

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_3
open IGBlueprint IGBlueprint.Lib.N29_1

/-- All clauses of the frozen 28.3 statement follow from simultaneous
alignment of the genuine entrance pair, using the earlier numbered nodes
for the contact rule, dyadic mixing and proper-window transfer. -/
theorem n28_3_of_entrance_alignment (k α β : ℝ) (hk : flowing k) (ha : -chi k < α)
    (hAlign : ∀ᵐ x ∂entrance (Seed.flow k α β), ∃ j : ℤ,
      (x.1.addIndex j).aligned (Seed.flow k α β) x.2.rep) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  intro p
  have hp : p.good := flow_good k α β hk ha
  have hq : p.q < 4 := hk.2
  have hrank := exists_ranks_of_entrance_alignment hp hq (n24_4 p hp).1 hAlign
  obtain ⟨hp,hr,hgraph,hrec,hproper⟩ := n28_3_of_ranks k α β hk ha hrank
  exact ⟨hp,hr,hgraph,hrec.2,hproper⟩

end IGBlueprint.Lib.N28_3
