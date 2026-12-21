import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_3_SeedList

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem read_labels {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Type} [MeasurableSpace X] {R : Ω → X} (hR : AEMeasurable R P)
    {K : X → Set ℂ} (hk : ∀ x, IsClosed (K x))
    (hu : ∀ A : Set ℂ, IsCompact A → MeasurableSet {x | A ⊆ (K x)ᶜ})
    {p : X → ℂ} (hp : Measurable p) {U : Window} {z : ℕ → ℂ}
    (hd : denseList U (fun j : ℕ => z (j+1))) (s : ℝ) :
    ∃ i : ℕ × ℕ → Ω → ℕ → ℕ,
      (∀ j, Recovers P R (fun x => (s,i j x))) ∧
      ∀ x a T, K (R x) = Passage.earlier a T → p (R x) = a.pos s →
        a.isolatedIn (a.I ∩ Iic T) s → s < T → a.pos s ∈ points U →
        (∃ F : Flattening, F.straight a s) →
        ∃ j, Function.Injective (z ∘ i j x) ∧ (∀ n, i j x n ≠ 0) ∧
          a.approaching s .left (z ∘ i j x) := by
  obtain ⟨f, hf, h⟩ := seed_list hk hu hp hd
  refine ⟨fun j x => f j (R x), fun j => ⟨hR, ?_⟩, ?_⟩
  · exact ⟨fun y => (s, f j y), measurable_const.prodMk (hf j), Eventually.of_forall fun _ => rfl⟩
  · intro x a T hK hpx hiso hsT hmem hF
    exact h (R x) a s T hK hpx hiso hsT hmem hF

end IGBlueprint.Lib.N27_3

