import IGBlueprint.Lib.N14_4Two
import IGBlueprint.Lib.N14_1FinTopEx

/-!
# Node 14.4 for two paths

`two_full`: the text of `N14_4.two_full_of`, with the proved node 5.3 (`N14_1FinTop.pairLaw_bichord`) in place of the frozen one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N14_4FinPr
open IGBlueprint IGBlueprint.Lib.N14_4

/-- **Both conclusions of 14.4 for two paths**, from the uniqueness of the bichord in the chart. -/
theorem two_full {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {U : Region} {a b : Sph} {f : SphereMap}
    (hf : StripChart f U a b) (hU : ∃! μ, BichordIn f k w μ) :
    (∃! μ : Measure (Fin 2 → Curve), OrderedIn f k w μ) ∧
    (k < 4 → ∀ μ : Measure (Fin 2 → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2 * (2 - 1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin 2, PathOf k (w.stack i) P (fun h => shift h (-2 * i.val * lam k)) (fun h => stackGraph k w h i)) := by
  refine ⟨two_of hU, fun h4 μ hμ => ⟨?_, fun i => pathOf_stack hk.1 hw.1 i⟩⟩
  simpa only [show (2 : ℝ) * (2 - 1 : ℕ) = 2 by norm_num] using
    two_stack_hasLaw hk.1 hw.1 hf.1.1.2 (N14_1FinTop.pairLaw_bichord hk hw fun h => (h4.ne h).elim) hU hμ

end IGBlueprint.Lib.N14_4FinPr
