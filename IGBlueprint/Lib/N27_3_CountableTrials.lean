import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- Countably many shrinking-trial tests, taken before any label is chosen. -/
theorem countable_trials {Ω ι : Type} [Countable ι] [MeasurableSpace Ω] {k : ℝ} {b : Background}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (ht : ShrinkingTrials k) (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    (T s : ι → Ω → ℝ) (i : ι → Ω → ℕ → ℕ)
    (hT : ∀ j, Ray.individual (around b.U (z 0)) P (fun x => γ x 0) (T j))
    (hi : ∀ j, Recovers P (Ray.markedRecord (around b.U (z 0)) (fun x => γ x 0) (T j))
      (fun x => (s j x, i j x))) :
    ∀ᵐ x ∂P, let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      ∀ j e, s j x < T j x → (a 0).isolatedIn ((a 0).I ∩ Iic (T j x)) (s j x) →
        (a 0).pos (s j x) ≠ z 0 → Function.Injective (z ∘ i j x) →
        (∀ n, i j x n ≠ 0) → (a 0).approaching (s j x) e (z ∘ i j x) →
        ∀ V ∈ 𝓝 ((a 0).pos (s j x)), ∃ m : ℕ, m ≠ 0 ∧ (a 0).trial (a m) k e (T j x) V := by
  have key : ∀ j (e : Side), ∀ᵐ x ∂P, let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      s j x < T j x → (a 0).isolatedIn ((a 0).I ∩ Iic (T j x)) (s j x) →
        (a 0).pos (s j x) ≠ z 0 → Function.Injective (z ∘ i j x) →
        (∀ n, i j x n ≠ 0) → (a 0).approaching (s j x) e (z ∘ i j x) →
        ∀ V ∈ 𝓝 ((a 0).pos (s j x)), ∃ᶠ n in atTop,
          (a 0).trial (a (i j x n)) k e (T j x) V :=
    fun j e => ht b P z θ h γ hf (T j) (s j) (i j) e (hT j) (hi j)
  have hboth : ∀ j, ∀ᵐ x ∂P, ∀ e : Side,
      let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      s j x < T j x → (a 0).isolatedIn ((a 0).I ∩ Iic (T j x)) (s j x) →
        (a 0).pos (s j x) ≠ z 0 → Function.Injective (z ∘ i j x) →
        (∀ n, i j x n ≠ 0) → (a 0).approaching (s j x) e (z ∘ i j x) →
        ∀ V ∈ 𝓝 ((a 0).pos (s j x)), ∃ᶠ n in atTop,
          (a 0).trial (a (i j x n)) k e (T j x) V := by
    intro j
    filter_upwards [key j .left, key j .right] with x h1 h2
    intro e
    cases e
    exacts [h1, h2]
  filter_upwards [ae_all_iff.2 hboth] with x hx
  intro a j e h1 h2 h3 h4 h5 h6 V hV
  obtain ⟨n, hn⟩ := (hx j e h1 h2 h3 h4 h5 h6 V hV).exists
  exact ⟨i j x n, h5 n, hn⟩

end IGBlueprint.Lib.N27_3
