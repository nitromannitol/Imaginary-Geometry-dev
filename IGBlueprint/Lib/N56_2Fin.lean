import IGBlueprint.Lib.Stm56_2
import IGBlueprint.Lib.N56_2FinWal

/-!
# Node 56.2: chronological order at a mixed contact

`n56_2`: the node, without any hypothesis. No open input is used: neither 53.1 nor 55.1.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint

theorem shared : Shared56_2 := n56_2_of_steps dataStep diskStep accessStep orderStep wallStep

/-- **Node 56.2.** -/
theorem n56_2 (K : ℝ) (p : Seed) (hK : narrow K) (hp : p.sector K)
    (hr : p.r ∈ Set.Ioo (period p.q/2) (2*lam K)) :
    ∀ᵐ h ∂wpField p.r, orderedBands p (sectorWalls p h.rep) (lowStrip K p h.rep) := shared K p hK hp hr

/-- The type is the frozen one. -/
example : IGBlueprint.Lib.Stm.n56_2 := @n56_2

end IGBlueprint.Lib.N56_2Fin
