import IGBlueprint.Lib.N33_1FinArMain

/-!
# Node 33.1: a filling chord has no holes

`holeStep`: **the step `HoleStep` of 33.1**. The visited points are the swallowed points (`Full.hull_iff`), so what is left
is the image of the half-plane under a Loewner map, which is connected.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Step 1 of 33.1: no holes, and the pole is visited only at the end.** -/
theorem holeStep : HoleStep := fun h19 _ _ hK hw =>
  ae_of_frame h19 hK hw fun _ h _ => ⟨h.noHoles, N33_1FinHo.times_pole h.nice⟩

end IGBlueprint.Lib.N33_1Fin
