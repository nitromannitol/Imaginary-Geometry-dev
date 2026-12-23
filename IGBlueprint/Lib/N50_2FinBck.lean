import IGBlueprint.Lib.N50_2FinStp
import IGBlueprint.Lib.N47_2FinEdg

/-!
# Node 50.2: the path runs backwards on both sides of each disk
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib

theorem backStep : BackStep := by
  intro X Z hZ C hC s
  obtain ⟨h1, -, -, -, -, -, h2, -⟩ := hZ
  have hne : C.leave ≠ C.enter := by
    obtain ⟨f, hf, -⟩ := hC.2.2.2; exact N47_2Fin.strip_ne hf
  have hp := hC.2.2.1 s
  have hA := N47_2Fin.between_arc (h1 s).1 hp hne
  have hs : (Z.across C s).trace ⊆ (Z s).trace := N15_8Fin.between_sub hp
  exact ⟨hs.trans (h2 s).1, fun x hx y hy => (hA.prec x hx y hy).trans ((h2 s).2 x (hs hx) y (hs hy))⟩

end IGBlueprint.Lib.N50_2Fin
