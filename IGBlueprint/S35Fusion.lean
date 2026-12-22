import IGBlueprint.S35FusionData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 35.1. One fixed angle. The constant is prescribed and h
itself is recovered, with its height fixed. -/
theorem n35_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : ℂ) (R m θ : ℝ)
    (hr : 0 < R) (z : ℕ → ℂ) (h : Ω → Fld (win {v | R < ‖v-a‖}))
    (γ : Ω → ℕ → Ray) (hd : denseRays P (fun _ => m) 2 θ z h γ) :
    Recovers P (fun x => geometries (win {v | R < ‖v-a‖}) z (γ x)) h := by
  sorry

/-- 35.2. b is arbitrary. The angular drift is √K b. -/
theorem n35_2 (K b C : ℝ) (a : CircleWord) (hK : 0 < K)
    (ha : a.legal) (hc : -2 < a.total) :
    (∀ᵐ r ∂radial K (b/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
    (a.total < K/2-2 → lastFusion K b C a) := by
  sorry

end IGBlueprint
