import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6ReceiverIndex

/-! # 27.1 board draft (igc-c2): chordal cap-step graphs from 4.1 and 4.6

These are the chordal step identities (`h2s` of `positive_of_corridor`) for the countable cap family
of the cap chain. For every valid nest, in particular every rational flared nest
`N4_6ReceiverIndex.nest j`, one measurable graph `G` decodes the chordal continuation through the
inner edge from the restarted local field, at every valid prefix stop (`N4_6.RestartInt`).

* The 4.1 launch clause is the first clause of the frozen, proved `n4_1` (S04Local).
* The interior Markov property comes from 4.6's interior restart families
  (`N4_6.markovInt_of_restart`, `N4_6RestartFamily.int_restartHyp`).
* The graph is the bare-word opening graph (`N4_6.exists_atOpening`), and
  `N4_6.restartInt_of` transports it to every restart.

No premise beyond `0 < k`. Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

/-- The 4.1 launch clause, from the proved frozen `n4_1`. -/
theorem launch41_of {k : ℝ} (hk : 0 < k) : N4_6.Launch41 k := (IGBlueprint.n4_1 k hk).1

/-- The interior Markov property of every nest, from 4.6's interior restart families. -/
theorem markovInt_all {k : ℝ} (hk : 0 < k) (N : Nest) : N4_6.MarkovInt N k :=
  N4_6.markovInt_of_restart hk fun _ _ hw hS => N4_6RestartFamily.int_restartHyp hk hw hS

/-- **A chordal restart graph for every valid nest.** One measurable `G` with `RestartInt N k G`:
at every valid prefix stop, under the coupled chordal law of every ready word, `G` applied to the
restarted local field is the restarted future through the inner edge. -/
theorem exists_restart_graph {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ N4_6.RestartInt N k G := by
  obtain ⟨G, hG⟩ := N4_6.exists_atOpening hk (launch41_of hk) N4_6.ready_bare hN
  exact ⟨G, hG.1, N4_6.restartInt_of hk (launch41_of hk) hN (markovInt_all hk N) hG⟩

/-- **Chordal restart graphs for the countable cap family.** One graph per rational flared nest. -/
theorem exists_restart_graphs {k : ℝ} (hk : 0 < k) :
    ∃ G : ∀ j : N4_6ReceiverIndex.FlaredIndex,
        Fld (N4_6ReceiverIndex.nest j).middle.inside → Curve,
      ∀ j, Measurable (G j) ∧ N4_6.RestartInt (N4_6ReceiverIndex.nest j) k (G j) := by
  choose G hG using fun j : N4_6ReceiverIndex.FlaredIndex =>
    exists_restart_graph hk (N4_6ReceiverIndex.nest_valid j)
  exact ⟨G, hG⟩

end IGBlueprint.Lib.N27_1
