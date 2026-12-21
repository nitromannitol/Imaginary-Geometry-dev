import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N42_1Spec

set_option autoImplicit false
open IGBlueprint

example : Outward.recordsOnly = Lib.N42_1Spec.recordsOnly := rfl
example : Outward.heights = Lib.N42_1Spec.heights := rfl
example : Outward.avoidsVertices = Lib.N42_1Spec.avoidsVertices := rfl
example : Outward.works = Lib.N42_1Spec.works := rfl
example : Outward.cutLaw = Lib.N42_1Spec.cutLaw := rfl
