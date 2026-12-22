import IGBlueprint.Lib.N28_4Defs
import IGBlueprint.S24Order
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N28_3EntranceRanks
import IGBlueprint.Lib.N28_3Rank

/-!
# Node 28.4: the graph facts of node 28.3 for the unforced seed

The statement is the unforced case of node 28.3, taken from its library pieces so that the
node file of 28.4 is not imported.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

theorem chi_pos28 {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith [hk.2]
  show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
  have : 1 < 2 / Real.sqrt k := (one_lt_div h0).2 h2
  linarith

theorem flow_graph {k : ℝ} (hk : flowing k) :
    let p := Seed.flow k 0 0
    p.good ∧ PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst ∧
      ∀ U m, properData U m → ProperGraph p U m := by
  intro p
  have ha : -chi k < 0 := neg_lt_zero.2 (chi_pos28 hk)
  have hp : p.good := Lib.N28_3.flow_good k 0 0 hk ha
  have hAlign := Lib.N28_3.ae_entrance_aligned hp
  have hRank := Lib.N28_3.exists_ranks_of_entrance_alignment hp hk.2 (n24_4 p hp).1 hAlign
  obtain ⟨_, _, hgraph, hrec, hproper⟩ := Lib.N28_3.n28_3_of_ranks k 0 0 hk ha hRank
  exact ⟨hp, hgraph, hrec, fun U m hU => (hproper U m hU).1⟩

end IGBlueprint.Lib.N28_4
