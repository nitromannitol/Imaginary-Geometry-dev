import IGBlueprint.Lib.N79_1PosPts

/-! The start of a line of an annular cut, for `N79_1PosLanTop` and `N79_1PosLanWrd`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1PosLan

open IGBlueprint IGBlueprint.Lib.N79_1Pos

theorem start_eq {I : AnnularCut} {j : Bool} : I.start j = pt (mark I j * Complex.I) := by
  cases j <;> simp [AnnularCut.start, mark]

end IGBlueprint.Lib.N79_1PosLan
