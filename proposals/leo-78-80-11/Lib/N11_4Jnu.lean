import IGBlueprint.Lib.N11_4JnuTop
import IGBlueprint.Lib.N11_4Rup
import IGBlueprint.Lib.N11_4WlkDep
import IGBlueprint.Lib.N11_4DnsTop
import IGBlueprint.Lib.N11_4GekTop

/-!
# Node 11.4 from what is still open

`n11_4_ofU`: the words of node 11.4 from `WalkFor AdmUsedK`, `RedrawFor AdmUsedK`, `ArrivalLocalStmt` and `MiddleStmt`.
Put in are the labels (`schemeKept`), the density (`densityRecord`), the departures with the repaired rear clause (`departureStmtU`),
the first reading (`readingsUp`), 11.1, 11.3 and the redrawn pieces (`redrawPiecesC`).
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.R11w.Jnu

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.R11w.Jn IGBlueprint.Lib.N11_4Gek

/-- **Node 11.4 from the four statements which are left.** -/
theorem n11_4_ofU (hWalk : WalkFor AdmUsedK) (hRedraw : RedrawFor AdmUsedK) (harr : ArrivalLocalStmt) (hmid : MiddleStmt)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofC (fun h => h.used.protected) schemeKept hWalk hRedraw Dns.densityRecord Lib.N11_4Wlk.departureStmtU harr hmid
    (fun _ _ hk hp _ => Rup.readingsUp hk hp) k hk p hp hw

end IGBlueprint.R11w.Jnu
