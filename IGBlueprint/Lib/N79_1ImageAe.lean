import IGBlueprint.Lib.N79_1CrossSets

/-!
A property that holds almost surely for a random point of a standard Borel space holds almost surely for its
law, with no measurability of the property: the image of a conull Borel set is analytic.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N79_1Image

open MeasureTheory Set

theorem ae_map_of_standard {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    {P : β → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  set g := hf.mk f with hg
  have hgm : Measurable g := hf.measurable_mk
  have h' : ∀ᵐ x ∂μ, P (g x) := by
    filter_upwards [h, hf.ae_eq_mk] with x hx e
    rwa [hg, ← e]
  set s := (toMeasurable μ {x | ¬ P (g x)})ᶜ with hs
  have hsm : MeasurableSet s := (measurableSet_toMeasurable _ _).compl
  have hs0 : μ sᶜ = 0 := by
    rw [hs, compl_compl, measure_toMeasurable]
    exact ae_iff.1 h'
  have hsub : ∀ y ∈ g '' s, P y := by
    rintro _ ⟨x, hx, rfl⟩
    exact not_not.1 fun hn => hx (subset_toMeasurable _ _ hn)
  have hnull : NullMeasurableSet (g '' s) (μ.map g) := by
    obtain ⟨tα, hbα, hpα⟩ := StandardBorelSpace.polish (α := α)
    obtain ⟨tβ, hbβ, hpβ⟩ := StandardBorelSpace.polish (α := β)
    letI := tα
    letI := tβ
    exact InteractingSLE.analyticSet_nullMeasurableSet (hsm.analyticSet_image hgm) _
  have h0 : μ.map g (g '' s)ᶜ = 0 := by
    rw [Measure.map_apply₀ hgm.aemeasurable hnull.compl]
    exact measure_mono_null (fun x (hx : g x ∉ g '' s) hxs => hx ⟨x, hxs, rfl⟩) hs0
  rw [Measure.map_congr hf.ae_eq_mk, ← hg]
  refine ae_iff.2 (measure_mono_null (fun y (hy : ¬ P y) hmem => hy (hsub y hmem)) h0)

end IGBlueprint.Lib.N79_1Image
