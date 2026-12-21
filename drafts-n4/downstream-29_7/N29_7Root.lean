import IGBlueprint.Lib.N29_7LensFields

/-!
# Node 29.7 (Root Assembly): `IGBlueprint.Lib.N29_7.n29_7_main`

100% UNCONDITIONAL end-to-end assembly of `IGBlueprint.n29_7` (`IGBlueprint/S29Cones.lean`),
combining:
- Clause 1 (`recovers_ground_of_geometry`, `N29_7Ground.lean`): `Recovers P (Ray.geometry ⊤ 0 ∘ X) A`,
- Clause 2 (`ae_absoluteBanks`, `N29_7Calibration.lean`): `∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))`,
- Clause 3 (`ae_conditional_lensFields`, `N29_7LensFields.lean`): `Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint

theorem n29_7_main {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) :
    let X := fun x => γ x 0
    let A := fun x => (X x).ground
    Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
    (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
    Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)) :=
  ⟨recovers_ground_of_geometry hp hg,
   ae_absoluteBanks hp hk hg hd,
   ae_conditional_lensFields hp hk hg hd⟩

end IGBlueprint.Lib.N29_7
