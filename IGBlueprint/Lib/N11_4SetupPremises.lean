import IGBlueprint.Lib.N11_4CompletionArc

/-!
# Node 11.4: the premises of the word and region steps from the setup of the alternative chord
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ : MidChord} {R : MidRec → Curve}
  {Φ : MidRec → SphereMap} {x : MidChord}

theorem TrimAltSetup.completionArc (S : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) : CompletionArc J₀ J₁ κ R x :=
  ⟨(S.done x ok hs).simple, (S.done x ok hs).joint⟩

theorem TrimAltSetup.gateNear (S : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) : GateNear J₀ J₁ κ phys x :=
  ⟨(S.gates x ok hs).low, (S.gates x ok hs).early⟩

theorem TrimAltSetup.gateFoot (S : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) : GateFoot J₀ J₁ κ phys x :=
  (S.gates x ok hs).foot

end IGBlueprint.Lib.N11_4

