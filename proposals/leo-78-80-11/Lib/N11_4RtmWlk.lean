import IGBlueprint.Lib.N11_4SdaDefs
import IGBlueprint.Lib.N7_3Fin
import IGBlueprint.Lib.N9_4Fin

/-! # Node 11.4: the flanks of a walk are simple half chords

`flk_half`: the flank of a walk on its own side (the wall, or the first walk) and the flank on the other side (the middle) are simple chords of the half
plane from `0` to the pole. This is what `N11_4Rdm2.HalfFlanks` asks. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Rtm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sde

variable {A : Scheme}

theorem flk_half (Φ : Strand A) {x y : Curve} (hx : x ∈ Φ.mids false) (hy : Φ.i = false → y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s) (t : Side) :
    halfChord (flk Φ x y t) ∧ (flk Φ x y t).Simple := by
  unfold flk
  split_ifs with h1 h2
  · exact ⟨N9_4Fin.ray_chord _, N7_3Fin.alongRay_simple _⟩
  · have := hy (by simpa using h2)
    exact ⟨this.2.1, this.1⟩
  · exact ⟨hx.1.1, hx.1.2.1⟩

end IGBlueprint.Lib.N11_4Rtm
