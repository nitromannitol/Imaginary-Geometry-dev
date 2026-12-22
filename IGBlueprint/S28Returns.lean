import IGBlueprint.S28ReturnsData
import IGBlueprint.Lib.N28_2Proof

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 28.2. The two-visit rule uses local arcs even at a multiple
physical visit. The two indices select the same argument window.
No requirement that the physical visits themselves be fresh. -/
theorem n28_2 (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    representsReturns p ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b p P (fun _ => 0) θ h γ →
      ∀ (O : Window) (l : Sheet), O ≤ b.U → l.z = 0 → l.«over» O →
      ∀ T, Typical p.q T →
      ∀ᵐ x ∂P, ∀ (m n : ℤ) (s t : ℝ),
        let a := Passage.fromRay b.U 0 (γ x 0) p (θ 0) m
        let c := Passage.fromRay b.U 0 (γ x 1) p (θ 1) n
        a.pairedAt c s t → a.pos s ∈ points O →
        l.marked b.U (γ x 0) s m → l.marked b.U (γ x 1) t n →
          LocalRule p.q T (l.field O p (h x)) a c s t := by
  exact Lib.N28_2Proof.n28_2 p hp hk hc

end IGBlueprint
