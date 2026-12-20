import IGBlueprint.Lib.N24_4Observation

/-! Pull a stopping time of the new ray back to the original
capacity clock. The stopping events need only be known modulo null sets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N24_4

theorem pull_known {Ω H K : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace K] {P Q : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T P Q)
    (F : Ω → H) (G : Ω → K) (c : H → K) (hc : Measurable c)
    (he : ∀ᵐ x ∂P, G (T x) = c (F x)) {A : Set Ω} (hA : Known Q (observed G) A) :
    Known P (observed F) (T ⁻¹' A) := by
  obtain ⟨B,⟨D,hD,rfl⟩,hB⟩ := hA
  rw [← hT.map_eq] at hB
  refine ⟨F ⁻¹' (c ⁻¹' D),⟨_,hc hD,rfl⟩,?_⟩
  filter_upwards [he,ae_of_ae_map hT.measurable.aemeasurable hB] with x hx ha
  change T x ∈ A ↔ c (F x) ∈ D
  rw [← hx]
  exact ha

theorem stop_view {P Q : Measure PlaneRay} {τ : PlaneRay → ℝ} {d : ℝ}
    (hT : MeasurePreserving (fun e : PlaneRay => e.viewedAt d) P Q)
    (hτ : RecordStop Q PlaneRay.past τ) :
    RecordStop P PlaneRay.past (fun e => τ (e.viewedAt d) + d) := by
  refine ⟨(hτ.1.comp_quasiMeasurePreserving hT.quasiMeasurePreserving).add_const d,?_⟩
  intro t
  have h := pull_known hT (fun e => e.past t) (fun e => e.past (t-d))
    (changePast d) (measurable_changePast d)
    (.of_forall fun e => by rw [past_view,sub_add_cancel]) (hτ.2 (t-d))
  convert h using 1
  ext e
  change τ (e.viewedAt d) + d ≤ t ↔ τ (e.viewedAt d) ≤ t-d
  rw [le_sub_iff_add_le]

end IGBlueprint.Lib.N24_4
