import IGBlueprint.Lib.N51_3FinStp
import IGBlueprint.Lib.N49_4FinCho
import IGBlueprint.Lib.N49_4FinOne

/-!
# Node 51.3: filling words

`chordStep`, `chordOne`: the two steps for filling words, from the finished work on 49.4 (`N49_4Fin.chordStep`, `N49_4Fin.oneStep`), which
does not use 51.3.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **Filling words**: the blocks are inserted into the chord. -/
theorem chordStep : ChordStep := by
  intro hI K w G hK _ hf hT hG z hz
  obtain ⟨⟨e, he⟩, -⟩ := N49_4Fin.lists
  exact N49_4Fin.chordStep hI.1 K w G e z hK hf hG.1 he hz ((hT.2 e he z hz).mono fun _ h => h.1)

/-- **The insertion into the chord is unique.** -/
theorem chordOne : ChordOne := N49_4Fin.oneStep

end IGBlueprint.Lib.N51_3Fin
