import IGBlueprint.Lib.N72_7FinAcv
import IGBlueprint.Lib.N72_7FinAcw
import IGBlueprint.Lib.N72_7FinAcfFld
import IGBlueprint.Lib.N72_7FinAcs

/-!
# Node 72.7: `AbsCut`

The four parts are proved in four files; `absCut_of'` puts them together.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N72_7Fin

/-- **`AbsCut`.** -/
theorem absCut : AbsCut := Acn.absCut_of' Acn.winStep Acs.swStep Acn.wordStep Acn.fldStep

end IGBlueprint.Lib.N72_7Fin
