import IGBlueprint.Arrivals
import IGBlueprint.Lib.N29_2Reindex

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem select_pair {ι Ω : Type} [MeasurableSpace Ω] {k : ℝ} {P : Measure Ω}
    {b : Background} {z : ι → ℂ} {θ : ι → ℝ} {h : Ω → Fld b.U} {γ : Ω → ι → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) (j : Fin 2 → ι) (hj : Function.Injective j) :
    OrdinaryFamily b k P (z ∘ j) (θ ∘ j) h (fun x i => γ x (j i)) := by
  obtain ⟨hk, hfit, hP, hlaw, hs, hind⟩ := hf
  exact ⟨hk, hfit, hP, hlaw, fun i => hs (j i),
    N29_2.independentOver_precomp_map hind j hj (fun _ => id) (fun _ => measurable_id)⟩

end IGBlueprint.Lib.N27_3
