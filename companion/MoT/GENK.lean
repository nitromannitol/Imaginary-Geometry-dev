import MoT.S08S1

/-!
# `GEN.coneCut_eq` of `SrfOpen.lean`, from 8.S1

A file of its own: `S08S1` loads `IGBlueprint.Lib.N80_5FinLvlExt`, `S13F` loads `IGBlueprint.Lib.OP80_5_RootExitCoupled`, and both declare
`IGBlueprint.Root80_5.Entrance`. So this file cannot be imported together with `S13F`, `S13C1` and what rests on them.
-/

set_option autoImplicit false

namespace MoT.GEN

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
theorem coneCut_eq : ∀ {γ W : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hW : 0 < W),
    ∀ᵐ q ∂coneSlit γ W, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q)) ∧
      ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
        coneCut γ q = plainBeads γ d.out := fun {_ _} hγ hW => (S08S1.slit_pieces hγ hW).1

end MoT.GEN
