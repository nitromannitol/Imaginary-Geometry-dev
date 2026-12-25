import IGBlueprint.Lib.PrintedP8f

/-!
# IG IV, Theorem 1.7: the second line in the whole plane

Statement only, nothing proved. The definitions are those of `PrintedP8f`.

**Version 3.** Before, the winding integers of `η₁` were kept up to `∃ k : Ω → ℤ`, a free function of the
sample: the differences of the integers are fixed by the path, so their common level was not stated at all.
Now they are counted from the first winding integer `n₂` of `η₂`: a change of the representative of the
field by a multiple of `2πχ` moves both by the same integer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- The same in the whole plane; the winding integers of `η₁` are counted from the first one of `η₂`. -/
def SecondLinePlaneStmt : Prop :=
  ∀ (κ θ₁ θ₂ : ℝ) (z₁ z₂ : ℂ), 0 < κ → κ < 4 → z₁ ≠ z₂ →
    let b := Background.plane (period κ)
    ∃ W : OpenPath → ℕ → Window, SideExhausts b.U z₁ W ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      RayFamily b (Seed.flow κ 0 0) P ![z₁, z₂] ![θ₁, θ₂] h γ →
      let e := fun x => Ray.geometry b.U z₂ (γ x 1)
      let n₂ := fun x => Ray.indices (around b.U z₂) (γ x 1) 0
      let R := fun x =>
        let r := cutReading b.U z₁ (W (e x)) (γ x 0)
        (r.1, fun i => r.2 i - n₂ x)
      AEMeasurable e P ∧ AEMeasurable R P ∧
      ∃ Q₀ : Kernel OpenPath (OpenPath × (ℕ → ℤ)), IsMarkovKernel Q₀ ∧
        P.map (fun x => (e x, R x)) = (P.map e).compProd Q₀ ∧
        ∀ᵐ y ∂P.map e, z₁ ∈ points (otherSide b.U z₁ y) →
          ∃ m : ℂ → ℝ,
            let bU := Background.proper (otherSide b.U z₁ y) m
            bU.fits (Seed.flow κ 0 0) ∧
            ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (h' : Ω' → Fld bU.U)
              (γ' : Ω' → Ray), IsProbabilityMeasure Q ∧ HasLawOn Q h' bU.law ∧
                RaySample bU (Seed.flow κ 0 0) Q z₁ θ₁ h' γ' ∧
                Q₀ y = Q.map (fun x => cutReading bU.U z₁ (W y) (γ' x))

end IGBlueprint.PrintedIV
