import IGBlueprint.Lib.N27_3GeoMain
import IGBlueprint.Lib.N27_3ShoreList
import IGBlueprint.Lib.N27_3_GatesLink

/-! The strict bounds of the receiver gap (node 27.3). -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N27_3

/-- The receiver gap of every gate is strictly bounded. -/
theorem strictBounds {k : ℝ} (hk : flowing k) :
    Typical k (fun g => {h | BoundedGap k g h}) :=
  strictBounds_of hk fun g hg => shoreList hk g hg (geo_time hk g hg)

end IGBlueprint.Lib.N27_3
