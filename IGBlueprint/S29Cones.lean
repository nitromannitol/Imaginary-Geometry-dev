import IGBlueprint.S29ConesData
import IGBlueprint.LensFields
import IGBlueprint.Lib.N29_7Fin
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.S29Banks

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 29.7. One geometry-chosen section is enough. Both the identity
of directed secant lifts and the absolute law are specified. -/
theorem n29_7 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)) := by
  exact (Lib.N29_7Fin.n29_7_of n29_5) p P θ h γ hp hk hg hd

/-- 29.8. Independence of the joint curve-field observations given
the directed old ray. The proper-domain clause only uses lenses
entirely inside U and only on actual arrival. -/
theorem n29_8 {Ω : Type} [MeasurableSpace Ω] (k α β : ℝ) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (γ : Ω → Fin 2 → Ray)
    (hk : flowing k) (ha : -chi k < α) (hl : 0 ≤ θ 0) (ho : θ 0 < θ 1)
    (hr : θ 1 < (Seed.flow k α β).r/chi k) :
    let p := Seed.flow k α β
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    let B := fun x => (X x).companion (γ x 1)
    (∀ h, conicPair p P θ h γ →
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      Conditional P A (fun x => (B x,(X x).groundField p (h x))) (LensGraphs p (θ 0) (θ 1))) ∧
    (∀ (U : Window) m (h : Ω → Fld U), properData U m →
      RayFamily (.proper U m) p P (fun _ => 0) θ h γ →
        ∀ᵐ x ∂P, properLensGraph p (θ 0) (θ 1) (h x) (X x) (γ x 1)) := by
  exact (Lib.N29_8Closed.n29_8_of n27_5 n28_2) k α β P θ γ hk ha hl ho hr

end IGBlueprint
