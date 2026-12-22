import IGBlueprint.Lib.N27_3_SelectPair

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- The two-line statements give the statements for every pair `(0,m)` of a
countable family. -/
theorem all_pairs {k : ℝ} (pair :
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t)
    {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ) :
    ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
      ∀ m : ℕ, m ≠ 0 →
        (∀ T s t, (a 0).firstAt (a m) T s t → (a 0).rule (a m) k s t) ∧
        ∀ s t, (a 0).freshAt (a m) s t → (a 0).matchedIn (a m) k s t →
          (a 0).matchedOut (a m) k s t := by
  dsimp only
  refine ae_all_iff.2 fun m => ?_
  by_cases hm : m = 0
  · exact Eventually.of_forall fun x h => absurd hm h
  have hj : Function.Injective (![0, m] : Fin 2 → ℕ) := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all
  filter_upwards [pair b P (z ∘ ![0, m]) ((fun _ => θ) ∘ ![0, m]) h
    (fun x i => γ x (![0, m] i)) (select_pair hf _ hj)] with x hx
  intro _
  simpa using hx

end IGBlueprint.Lib.N27_3
