import IGBlueprint.Lib.N29_12FinAnal

/-!
# Node 29.16: a Borel map from an analytic graph

`exists_borel_of_unique`: an analytic relation which has exactly one value at each point of an
analytic set is there the graph of a Borel map of the whole space. No measure is involved, so the
map serves for all laws at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_16Fin

theorem exists_borel_of_unique {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty Y] {A : Set X} {R : Set (X × Y)} (hR : AnalyticSet R)
    (hA : AnalyticSet A) (hex : ∀ x ∈ A, ∃ y, (x, y) ∈ R)
    (hun : ∀ x ∈ A, ∀ y y', (x, y) ∈ R → (x, y') ∈ R → y = y') :
    ∃ G : X → Y, Measurable G ∧ ∀ x ∈ A, (x, G x) ∈ R := by
  classical
  let V : Set Y → Set X := fun B => A ∩ Prod.fst '' (R ∩ Prod.snd ⁻¹' B)
  have hV : ∀ B, MeasurableSet B → AnalyticSet (V B) := fun B hB =>
    N29_12Fin.analytic_inter hA ((N29_12Fin.analytic_inter hR (measurable_snd hB).analyticSet).image_of_continuous continuous_fst)
  have hsep : ∀ n : ℕ, ∃ u, V (MeasurableSpace.natGeneratingSequence Y n) ⊆ u ∧
      Disjoint (V (MeasurableSpace.natGeneratingSequence Y n)ᶜ) u ∧ MeasurableSet u := fun n => by
    have hB := MeasurableSpace.measurableSet_natGeneratingSequence (α := Y) n
    refine (hV _ hB).measurablySeparable (hV _ hB.compl) (Set.disjoint_left.2 ?_)
    rintro _ ⟨hx, ⟨x, y⟩, ⟨h1, h2⟩, rfl⟩ ⟨-, ⟨x', y'⟩, ⟨h3, h4⟩, h5⟩
    obtain rfl : x' = x := h5
    exact h4 (hun _ hx _ _ h1 h3 ▸ h2)
  choose u hu1 hu2 hu3 using hsep
  let b : X → ℕ → Bool := fun x n => decide (x ∈ u n)
  have hb : Measurable b := measurable_pi_iff.2 fun n =>
    measurable_to_bool (by simpa [b, preimage] using hu3 n)
  have he : MeasurableEmbedding (MeasurableSpace.mapNatBool Y) :=
    (MeasurableSpace.measurable_mapNatBool Y).measurableEmbedding
      (MeasurableSpace.injective_mapNatBool Y)
  refine ⟨he.invFun ∘ b, he.measurable_invFun.comp hb, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hex x hx
  have hbx : b x = MeasurableSpace.mapNatBool Y y := by
    funext n
    by_cases h : y ∈ MeasurableSpace.natGeneratingSequence Y n
    · have h1 : x ∈ u n := hu1 n ⟨hx, (x, y), ⟨hy, h⟩, rfl⟩
      simp [b, MeasurableSpace.mapNatBool, h, h1]
    · have h1 : x ∉ u n := Set.disjoint_left.1 (hu2 n) ⟨hx, (x, y), ⟨hy, h⟩, rfl⟩
      simp [b, MeasurableSpace.mapNatBool, h, h1]
  show (x, he.invFun (b x)) ∈ R
  rw [hbx, he.leftInverse_invFun]
  exact hy

end IGBlueprint.Lib.N29_16Fin
