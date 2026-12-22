import IGBlueprint.Lib.N34_4MarkDefs
import IGBlueprint.Lib.N34_4MarkLens
import IGBlueprint.Lib.ConicCanonical

/-! Node 34.4, piece `mark_lens` of `tasks/34.4/NoiseMarkRoot.lean`: a.s. in the first
ray the mark lies in a scaled lens of that ray. Node 29.7 is a hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (fp rayA)

variable {Ω : Type} [MeasurableSpace Ω]

theorem mark_lens (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (w : ℂ) (hw : w ≠ z) :
    ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧ w-z ∈ f.physical := by
  have hp : (fp k).good := Lib.PlaneTurn.flow_good S.hk
  have hq : (fp k).q < 4 := S.hk.2
  exact mark_lens_of_canonical k P γ S.hk S.hk.2 h29_7
    (Lib.ConicCanonical.conicPair_canonical hp hq S.hc) (w - z) (sub_ne_zero.2 hw)

end IGBlueprint.Lib.N34_4
