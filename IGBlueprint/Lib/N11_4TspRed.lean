import IGBlueprint.Lib.N11_4RdmDep

/-!
# Node 11.4: the path of almost every departure of the redrawn chord is a stub

`redraw_stub` has the text of `N11_4Rok.stub_ae`, in a file below `N11_4RdmRoot`, so that `N11_4RdmRoot` can use it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Tsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N13_1Fin
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Rdm

/-- Almost every departure of the redrawn chord is a stub. -/
theorem redraw_stub {k : ℝ} (hk : ordinary k) {p : Profile} (hp : p.valid) (h1 : p.one = none) {S : Shields} (hS : usable S) {J₀ : Junction}
    (ok₀ : J₀.OK) (D₀ : ℝ) : ∀ᵐ u ∂fr k J₀ (redrawData k p S) D₀, Stub (zoomEnd J₀.e (-(h₀ J₀ D₀)) u) := by
  obtain ⟨hg, hl, hla, hgo⟩ := redraw_good hk hp hS
  exact (N11_4Pok.departure hk hg hl hla hgo ((redraw_inner hk h1 hS).mono fun c hc => hc.1) ok₀ D₀).mono fun u hu => hu.2.1

end IGBlueprint.Lib.N11_4Tsp

end
