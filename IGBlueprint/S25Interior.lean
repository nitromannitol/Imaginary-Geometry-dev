import IGBlueprint.S25InteriorData
import IGBlueprint.InteriorTests
import IGBlueprint.RayFamilies
import IGBlueprint.Boundary
import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N25_6InteriorComplete
import IGBlueprint.Lib.N25_6Tested
import IGBlueprint.Lib.N25_6RootAssembly
import IGBlueprint.Lib.N25_6ProperSeed

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 25.6. The Jordan disk is given in a half-plane coordinate with
any finite step heights there. The comparison at two openings uses
the same genuine collars as 4.1. -/
theorem n25_6 (k : ℝ) (hk : flowing k) :
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed k z y.1 x s F α) ∧
        ∀ s F α, Aimed k z y.1 x s F α → terminalTest k d x α := by
  have hi := Lib.N25_6.interior_complete (k := k) hk.1
  exact ⟨hi, Lib.N25_6.corridor_comparison k hk,
    Lib.N25_6.terminal_complete hk hi
      (Lib.N23_1Strict.n23_1_strict (Seed.flow k 0 0) (Lib.N25_6.ordinary_seed_good hk) hk.2).2.1⟩

end IGBlueprint
