import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_Recruit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem recruit_all {ι Y : Type} [MeasurableSpace Y]
    {Q : Measure (ι → Y)} [IsProbabilityMeasure Q]
    (hi : iIndepFun (fun i (z : ι → Y) => z i) Q)
    {f : ℕ → ℕ → ι} (hf : ∀ j, Function.Injective (f j))
    (B : ℕ → ℕ → Set Y) (hb : ∀ i j, MeasurableSet (B i j))
    (he : ∀ i j n, Q {z | z (f j n) ∈ B i j} = Q {z | z (f j 0) ∈ B i j}) :
    ∀ᵐ z ∂Q, ∀ i, (∃ j, 0 < Q {u | u (f j 0) ∈ B i j}) →
      ∃ j n, z (f j n) ∈ B i j := by
  rw [ae_all_iff]
  intro i
  by_cases h : ∃ j, 0 < Q {u | u (f j 0) ∈ B i j}
  · obtain ⟨j, hj⟩ := h
    exact (recruit hi (hf j) (hb i j) hj (he i j)).mono fun z ⟨n, hn⟩ _ => ⟨j, n, hn⟩
  · exact Eventually.of_forall fun _ h' => absurd h' h
