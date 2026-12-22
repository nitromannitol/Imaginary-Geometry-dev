import IGBlueprint.Lib.N28_2Link
import IGBlueprint.Lib.N28_2ContactPolicy
import IGBlueprint.Lib.N27_3Final
import IGBlueprint.Lib.N27_3_SlitTransfer
import IGBlueprint.Lib.N34_4Null44

/-! Node 28.2 with one open piece, the reading of the marked strand (`Marked28`): continuation at a
matched meeting is node 27.3 and the contact step takes the null statement of node 34.4. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib

theorem n28_2_of_marked (h₂₈ : Marked28) (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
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
  exact link (fun hk => N27_3.slit_of hk (N27_3.slitTransition hk) (N27_3.slitTransfer _ hk))
    (fun hp hk hc _ hv _ hτ => contact_step N34_4.null44 h₂₈ hp hk hc hv hτ) p hp hk hc

end IGBlueprint.Lib.N28_2
