import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N23_1HarmonicRestart

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_4

/-- A bad set that is null on almost every receiver fiber is avoided on the gate event. -/
theorem integrate_readsSecond_fiber_ae {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Curve} {hB : HField → HField} {κ : Curve → Measure (Curve × HField)}
    (hGiven : Given P A (fun h => (B h, hB h)) κ)
    {E : Set HField} (hEm : MeasurableSet E)
    {G_prop : HField → Prop} (hG_ae : ∀ᵐ h ∂P.restrict E, G_prop h)
    {Bad : Set (Curve × (Curve × HField))} (hBad_m : MeasurableSet Bad)
    {Target : HField → Prop}
    (hBad_cov : ∀ h ∈ E, G_prop h → ¬ Target h → (A h, (B h, hB h)) ∈ Bad)
    (hfiber : ∀ᵐ c ∂P.map A, ∀ᵐ x ∂κ c, (c, x) ∉ Bad) :
    ∀ᵐ h ∂P.restrict E, Target h := by
  have hfib : ∀ᵐ h ∂P, ∀ᵐ x ∂κ (A h), (A h, x) ∈ Badᶜ := ae_of_ae_map hGiven.1 hfiber
  have : Nonempty (Curve × HField) := by
    obtain ⟨h⟩ := nonempty_of_isProbabilityMeasure P
    exact ⟨(B h, hB h)⟩
  have hall := N23_1.ae_of_given_on_samples hGiven hBad_m.compl hfib
  filter_upwards [ae_restrict_of_ae hall, hG_ae, ae_restrict_mem hEm] with h hD hG hE
  by_contra hT
  exact hD (hBad_cov h hE hG hT)

end IGBlueprint.Lib.N27_4
