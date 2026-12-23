import IGBlueprint.S35FusionData
import IGBlueprint.Lib.N35_2FusionGiven
import IGBlueprint.Lib.N35_2ClusterConvergence
import IGBlueprint.Lib.N35_1Final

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
  exact IGBlueprint.Lib.N35_1.root_of @n34_5 P a R m θ hr z h γ hd

/-- 35.2. b is arbitrary. The angular drift is √K b. -/
theorem n35_2 (K b C : ℝ) (a : CircleWord) (hK : 0 < K)
    (ha : a.legal) (hc : -2 < a.total) :
    (∀ᵐ r ∂radial K (b/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
    (a.total < K/2-2 → lastFusion K b C a) := by
  refine ⟨?_, fun hsub => ⟨
    (IGBlueprint.Lib.N35_2.diskK_fusion_given (b := b) (C := C) hK ha hc hsub).1,
    IGBlueprint.Lib.N35_2.diskK_normalized_fusion_given (b := b) (C := C) hK ha hc hsub⟩⟩
  filter_upwards [IGBlueprint.Lib.N35_2.legal_radial_global (μ := b/Real.sqrt K) hK ha,
    IGBlueprint.Lib.N35_2.ae_allword_tip_convergence (μ := b/Real.sqrt K) hK ha hc] with r hr ht
  exact ⟨hr.1, hr.2, ht⟩

end IGBlueprint
