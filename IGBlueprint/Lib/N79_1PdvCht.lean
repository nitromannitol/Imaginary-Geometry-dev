import IGBlueprint.Lib.N79_1PdvStp
import IGBlueprint.Lib.N79_1FedPdcTop

/-!
# Second line of node 79.1: `DoorChartT`

The proof of `N79_1FedPdc.doorChart`; it uses of the path only that it is a good driver.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Pdv

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPdc

/-- **`DoorChartT`.** -/
theorem doorChartT : DoorChartT := by
  intro I hI ht x r hA A τ Pt hP s hs c ε h1 k o ρ h2 d hd hF ⟨ζ₀, h0, z, hz, e⟩
  have S := sml h1 h2 hd
  rw [N36_2Fin.Rad.points_dWin] at hz
  have hq : Q I d ζ₀ ∈ radialDomain r.W s := by
    have := (hA.gen0 s).2.2.1.mapsTo hz
    show stubMap I (-Complex.I * d.Θ ζ₀) ∈ _
    rw [← e]; exact this
  exact chart S hI ht hA fun ζ h => in_dom S hI ht hA hP hs hF h0 hq h

end IGBlueprint.Lib.N79_1Pdv
