import IGBlueprint.Lib.N11_4TrimRegionMarks
import IGBlueprint.Lib.N11_4TrimRegionSides
import IGBlueprint.Lib.N11_4TrimRegionFar

/-! # Node 11.4: the region step of the trimmed alternative chord, from its sides

One statement is a hypothesis and is not proved here: `TrimAltSidesStep`, the description of each side of the alternative chord.  The field
`far₁` is `trimAltFarStep` (module `N11_4TrimRegionFar`).  `GateNear` and `GateFoot` on the gates and `CompletionArc` on the completion are
the hypotheses under which the sides are described. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4W

/-- **The region and the gates**, with the room clause of the first end. -/
theorem trimAltRegionStep_of_sides {κ : Shape} (h : TrimAltSidesStep κ) :
    MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
      J₀.LabelRoom κ → ∀ (N : ℕ) (B : ℝ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
        ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → GateNear J₀ J₁ κ phys x →
          CompletionArc J₀ J₁ κ R x → GateFoot J₀ J₁ κ phys x → TrimWordAt J₀ J₁ κ ρ r₀ r₁ N B Φ (trim J₀ J₁ κ x) →
          TrimRegionAt J₀ J₁ κ phys (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)) x := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom N B phys W x₀ R Φ setup x ok hs hg arc foot hword
  have side := h J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom phys W x₀ R Φ setup x ok hs hg arc foot
  obtain ⟨-, -, same, near⟩ := trimRegion_base hE hκ₀ hroom setup ok hs N
  exact ⟨trimRegion_clear hE hκ₀ hroom setup ok hs hword side,
    trimRegion_sidesAlt hE hκ₀ hroom setup ok hs N, same, near,
    trimAltFarStep κ J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ hroom N phys W x₀ R Φ setup x ok hs⟩

end IGBlueprint.Lib.N11_4
