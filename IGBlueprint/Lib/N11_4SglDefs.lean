import IGBlueprint.Lib.N11_4SdgDefs

/-! # Node 11.4, the walk side: the corrected text of `LawStep`

`LawStep` of `N11_4SdgDefs` is false when the end `φ pole` of the walk lies on the gate: the walk may then come to the gate at its very end only, where no stroke is
under way. `LawStepP` is the same text with the hypothesis `φ pole ∉ half`; `N11_4SglTop` proves it for the passes of `BedOf`, and `GoodStepW` from it. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdg
open IGBlueprint.Lib.N11_4Strokes (upLaw)

/-- **Part 6, corrected.** At the gate of the far box a stroke is under way, and given the path the rest in the tube has the law of the domain `d`. -/
def LawStepP : Prop := ∀ {A : Scheme} (Φ : Strand A), ordinary Φ.k → ∀ (t : Side) (w : Wall) (φ : SphereMap), w.valid → Cht φ → φ (pt 0) ∉ half →
  φ pole ∉ half → Φ.F₁.F.outer.valid → Φ.F₁.F.box.valid → Φ.F₁.F.box.v ⊆ half → Off Φ t w φ →
  let μ : Measure Curve := (upLaw Φ.k t w).map fun c => c.map φ
  (∀ᵐ c ∂μ, c ∈ Hit Φ → ∃ c' z b d, Under t w φ Φ (c.through (gt Φ)) c' z b d) ∧
  ∀ K : Kernel Curve Curve, IsFiniteKernel K → (∀ P c z b d, Under t w φ Φ P c z b d → K P = awl Φ d) →
    (μ.restrict (Hit Φ ∩ Fol Φ)).map (fun c => (c.through (gt Φ), c.after (c.through (gt Φ)))) =
      ((μ.restrict (Hit Φ)).map fun c => c.through (gt Φ)) ⊗ₘ (K.map (zoomEnd Φ.J₁.e (-(ht Φ))))

end IGBlueprint.Lib.N11_4Sgl
