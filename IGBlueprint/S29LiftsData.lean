import IGBlueprint.S28GraphData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Passage

def line (a : Passage) :=
  a.I = univ ∧ Continuous a.pos ∧ Function.Injective a.pos ∧
    Tendsto (Complex.re ∘ a.pos) atBot atBot ∧ Tendsto (Complex.re ∘ a.pos) atTop atTop

/-- A proper log line has bounded height in bounded real slabs.
Use the upper and lower ends of a fixed vertical as test points. -/
def above (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

def below (a : Passage) : Set ℂ :=
  {z | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range a.pos)ᶜ (y*Complex.I)}

def between (a b c : Passage) :=
  range b.pos ⊆ closure a.above ∩ closure c.below

end Passage

def sheets (p : Seed) (θ : ℝ) (γ : Ray) := Passage.logLine ⊤ γ p θ

def conicPair {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) :=
  RayFamily (.plane p.r) p P (fun _ => 0) θ h γ

variable {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)

end IGBlueprint
