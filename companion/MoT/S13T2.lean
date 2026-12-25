import IGBlueprint.Lib.N14_2Slit
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N80_4FinChn
import MoT.S13T2F

/-!
# 13.T2 (clause 2 of 13.3) and 13.V1 (observation for chains)

* `observation`: 13.V1. The chains have a Borel code (`S13T2A` to `S13T2E`); on the image of a Borel subset of full measure of `G` the code of the
  ambient chain is a function of the codes of the two sides (Lusin), and `S03A11.determination` applies.
* `thin_seam`: 13.T2. Both the ambient chain and the chain of the pieces on the left are thin (`S13T2H`); the rest is deterministic (`S13T2G`).
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S13T2

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **13.V1** (`07-charts.tex` 69 to 83, 138 to 163), observation for chains. -/
theorem observation : ∀ {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) {P : MeasureTheory.Measure (RawChain (Dec IGBlueprint.hWin 1))} [MeasureTheory.IsProbabilityMeasure P] {ρA ρB : MeasureTheory.Measure (RawChain IGBlueprint.HField)}
    [MeasureTheory.IsProbabilityMeasure ρA] [MeasureTheory.IsProbabilityMeasure ρB] (hA : ∀ᵐ r ∂ρA, MoT.Sk13.RegChain γ r) (hB : ∀ᵐ r ∂ρB, MoT.Sk13.RegChain γ r)
    (hP : ∀ᵐ r ∂P, MoT.Sk13.RegChain γ (forget r)) (hS : IGBlueprint.HasLawOn P (MoT.Sk13.sides γ) ((ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ))))
    {G : Set (RawChain (Dec IGBlueprint.hWin 1))} (hG : ∀ᵐ r ∂P, r ∈ G) (hdet : ∀ r ∈ G, ∀ r' ∈ G, MoT.Sk13.sides γ r = MoT.Sk13.sides γ r' → beads γ r = beads γ r'),
    IGBlueprint.Recovers P (MoT.Sk13.sides γ) (beads γ) := fun _ _ _ _ _ _ _ hA hB hP hS _ hG hdet => observation_aux hA hB hP hS hG hdet

end MoT.S13T2
