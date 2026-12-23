import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N57_2FinUnq

/-!
# Node 72.3: `UniqStep`

The band of a shape is determined by its closed set, which is the filling of the lifted path.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **`UniqStep`.** -/
theorem uniqStep : UniqStep := by
  rintro p x Z Z' ⟨h1, -, ⟨h2, h3, -, -⟩, -⟩ ⟨-, -, ⟨h2', h3', -, -⟩, -⟩
  exact N57_2Fin.banks_eq h2 h2' rfl rfl h1.2.1 (h3.trans h3'.symm)

end IGBlueprint.Lib.N72_3Fin
