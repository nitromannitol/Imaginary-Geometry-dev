import IGBlueprint.Lib.N11_4JnsTop
import IGBlueprint.Lib.N11_4JnsFree
import IGBlueprint.Lib.N11_4Jnu
import IGBlueprint.Lib.N11_4RtmOne

/-!
# Node 11.4 from the walks and the middle comparison with a trimmed reference

`n11_4_ofS`: `n11_4_ofU` (`N11_4Jnu`) without `MiddleStmt`. Left are the walks (`WalkFor AdmUsedK`) and `MiddleTrimAtS` at the two shapes of the middle
box: `.redraw` for the redrawn chord (`redrawForK_one`) and `.free` for the protected chord (`middleAt_of_trim`).
`n11_4_ofR`: the second is a case of the first (`middleFree`), so that `MiddleTrimAtS .redraw` alone is left.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Jns

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.R11w.Jn IGBlueprint.Lib.N11_4Gek IGBlueprint.Lib.N11_4Rdm2

/-- Node 11.4 from the walks, the redrawn chord and the middle comparison between the walls. -/
theorem n11_4_ofF (hWalk : WalkFor AdmUsedK) (hRedraw : RedrawFor AdmUsedK) (hF : MiddleAtU .free)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofC (fun h => h.used.protected) schemeKept hWalk hRedraw R11w.Dns.densityRecord Lib.N11_4Wlk.departureStmtU hF
    (fun _ _ hk hp _ => R11w.Rup.readingsUp hk hp) k hk p hp hw

/-- **Node 11.4 from the walks and the middle comparison at two shapes.** -/
theorem n11_4_ofS (hWalk : WalkFor AdmUsedK) (hR : MiddleTrimAtS .redraw) (hF : MiddleTrimAtS .free)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofF hWalk (N11_4Rtm.redrawForK_one hR) (middleAt_of_trim hF).used k hk p hp hw

/-- **Node 11.4 from the walks and the middle comparison between the shields.** -/
theorem n11_4_ofR (hWalk : WalkFor AdmUsedK) (hR : MiddleTrimAtS .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∃ (n : ℕ) (a : Fin n → ℝ), coversGates a ∧
      ∀ᶠ L : ℝ in atTop, ∀ T : End → BandTests,
        (∀ e, (T e).valid p e 40 L (fun i => a i * L)) →
        ∃ A : Scheme,
          (∀ e, (A e).valid p e L ∧ (A e).covers p e L (T e)) ∧
          Factorization A p k L :=
  n11_4_ofF hWalk (N11_4Rtm.redrawForK_one hR) (middleFree (middleAt_of_trim hR)) k hk p hp hw

end IGBlueprint.Lib.N11_4Jns
