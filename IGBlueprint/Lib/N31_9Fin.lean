import IGBlueprint.Lib.Stm31_9
import IGBlueprint.Lib.N31_9FinAsm

/-!
# Node 31.9: the field is a function of the rays of one angle, `k ≠ 2`

If `2 / (4 - k)` is not an integer, this is the first clause of 31.8. In the other case two conditionally independent samples with the
same geometries have the same field (`field_same`): a difference of their integers would jump by at least three periods across an arc,
and the lattice law of the integers given the geometries forbids this.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N31_9Fin

open IGBlueprint IGBlueprint.Lib.N31_8Fin

/-- **Node 31.9.** -/
theorem n31_9 : IGBlueprint.Lib.Stm.n31_9 := by
  intro Ω _ U P m k θ z h γ ha hk
  by_cases hint : ∃ i : ℤ, 2 / (4 - k) = i
  · have hY : AEMeasurable (fun x => geometries U z (γ x)) P := N31_3Fin.aem_geometries ha.2.2
    obtain ⟨Ω', _, Q, h₁, h₂, γ₁, γ₂, -, -, a₁, a₂, -, -, e, -, hrec⟩ := pairs P m k θ θ z z h γ γ ha ha
    obtain ⟨-, f, hf, hfe⟩ := hrec (field_same hk hint a₁ a₂ e)
    exact ⟨hY, fun y => f (y, y), hf.comp (measurable_id.prodMk measurable_id), hfe⟩
  · exact (N31_8Fin.n31_8 P m k θ z h γ ha).1 hint

end IGBlueprint.Lib.N31_9Fin
