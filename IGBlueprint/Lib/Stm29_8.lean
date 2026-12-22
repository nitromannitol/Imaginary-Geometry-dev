import IGBlueprint.S29ConesData
import IGBlueprint.LensFields

/-! The statement of node 29.8 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 29.8. -/
abbrev n29_8 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (ha : -chi k < α) (hl : 0 ≤ θ 0) (ho : θ 0 < θ 1)
    (hr : θ 1 < (Seed.flow k α β).r/chi k),
    let p := Seed.flow k α β
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    let B := fun x => (X x).companion (γ x 1)
    (∀ h, conicPair p P θ h γ →
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
    (∀ (U : Window) m (h : Ω → Fld U), properData U m →
      RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
        ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1))

end IGBlueprint.Lib.Stm
