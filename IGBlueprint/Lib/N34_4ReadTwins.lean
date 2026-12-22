import IGBlueprint.Laws

/-!
Node 34.4, `bandReading`, piece A1 (`read_of_twins`): on a standard Borel sample space, a bit that takes the same value
on any two points of a conull set with the same code is recovered from whatever recovers the code.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N34_4

/-- A1. The sample space must be standard Borel: on a general one the statement is false (graph of a non-measurable
function). -/
theorem read_of_twins {Ω X S : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [MeasurableSpace S] [StandardBorelSpace S] (J : Measure Ω) [IsFiniteMeasure J] (G : Ω → X) (g : Ω → S)
    (hg : Recovers J G g) (E : Ω → Bool) (hE : AEMeasurable E J) (D : Set Ω) (hD : ∀ᵐ x ∂J, x ∈ D)
    (h : ∀ x ∈ D, ∀ y ∈ D, g x = g y → E x = E y) : Recovers J G E := by
  obtain ⟨hG, f, hf, hfg⟩ := hg
  refine ⟨hG, ?_⟩
  set q : Ω → S := fun x => f (hG.mk G x) with hq
  have hqm : Measurable q := hf.comp hG.measurable_mk
  have hN : ∀ᵐ x ∂J, x ∈ D ∧ g x = q x ∧ E x = hE.mk E x := by
    filter_upwards [hD, hfg, hG.ae_eq_mk, hE.ae_eq_mk] with x h1 h2 h3 h4
    exact ⟨h1, by rw [← h2, h3], h4⟩
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  have hB : ∀ x ∈ tᶜ, x ∈ D ∧ g x = q x ∧ E x = hE.mk E x := by
    intro x hx
    by_contra hc
    exact hx (ht hc)
  let A : Bool → Set S := fun b => q '' (tᶜ ∩ hE.mk E ⁻¹' {b})
  let := upgradeStandardBorel S
  have hA : ∀ b, AnalyticSet (A b) := fun b =>
    (htm.compl.inter (hE.measurable_mk (measurableSet_singleton b))).analyticSet_image hqm
  have hdis : Disjoint (A true) (A false) := by
    rw [Set.disjoint_left]
    rintro s ⟨x, ⟨hxt, hxE⟩, rfl⟩ ⟨y, ⟨hyt, hyE⟩, hxy⟩
    obtain ⟨hxD, hxg, hxm⟩ := hB x hxt
    obtain ⟨hyD, hyg, hym⟩ := hB y hyt
    have := h x hxD y hyD (by rw [hxg, hyg, hxy])
    rw [hxm, hym, show hE.mk E x = true from hxE, show hE.mk E y = false from hyE] at this
    exact Bool.noConfusion this
  obtain ⟨U, h1, h2, hU⟩ := (hA true).measurablySeparable (hA false) hdis
  classical
  refine ⟨fun a => decide (f a ∈ U), ?_, ?_⟩
  · exact (measurable_to_bool (by
      have : (fun a => decide (f a ∈ U)) ⁻¹' {true} = f ⁻¹' U := by
        ext a; simp
      rw [this]; exact hf hU))
  · have ht' : ∀ᵐ x ∂J, x ∈ tᶜ := compl_mem_ae_iff.2 ht0
    filter_upwards [ht', hG.ae_eq_mk, hE.ae_eq_mk] with x hxt h3 h4
    have hqx : f (G x) = q x := by rw [hq, h3]
    rw [h4, hqx]
    cases hb : hE.mk E x
    · have : q x ∈ A false := ⟨x, ⟨hxt, hb⟩, rfl⟩
      exact decide_eq_false (Set.disjoint_left.1 h2 this)
    · have : q x ∈ A true := ⟨x, ⟨hxt, hb⟩, rfl⟩
      exact decide_eq_true (h1 this)

end IGBlueprint.Lib.N34_4
