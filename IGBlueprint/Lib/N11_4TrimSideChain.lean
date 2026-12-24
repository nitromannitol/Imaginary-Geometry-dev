import IGBlueprint.Lib.N11_4TrimSideStmt
import IGBlueprint.Lib.N11_4TrimRegion

/-!
# Node 11.4: the chain behind a gate seen from a side

The compact connected set of `side_near`: it joins the two ends of the gate crosscut, lies in what is cut out of the half-plane by the region
of the trimmed record, and stays in the deep part.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {i : Fin 2} {g : Gate} {y e₁ e₂ : ℝ}

/-- The two ends of the gate crosscut are joined by a compact connected set off the region, short of the far end. -/
theorem side_chain (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) :
    ∃ S : Set Sph, IsCompact S ∧ IsPreconnected S ∧
      phys (x.key J₀ J₁ κ) i ⟨0, 0⟩ ∈ S ∧ phys (x.key J₀ J₁ κ) i ⟨0, 1⟩ ∈ S ∧
      S ⊆ regionCut J₀ J₁ κ x₀ R x ∧ S ⊆ J₀.e.near (x.D₀ + (J₀.box κ).off - 20 * J₀.L) := by
  sorry

end IGBlueprint.Lib.N11_4
