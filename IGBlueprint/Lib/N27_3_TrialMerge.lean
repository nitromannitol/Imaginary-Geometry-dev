import IGBlueprint.Lib.N27_3_TrialTrim
import IGBlueprint.Lib.N27_3_ClearTube
import IGBlueprint.Lib.N27_3_CountableTrials

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- One countable event gives, at every admissible cursor, a helper label with
a short matched piece. -/
theorem merge_label {Ω ι : Type} [Countable ι] [MeasurableSpace Ω] {k : ℝ} {b : Background}
    {P : Measure Ω} {z : ℕ → ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (ht : ShrinkingTrials k) (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    (T s : ι → Ω → ℝ) (i : ι → Ω → ℕ → ℕ)
    (hT : ∀ j, Ray.individual (around b.U (z 0)) P (fun x => γ x 0) (T j))
    (hi : ∀ j, Recovers P (Ray.markedRecord (around b.U (z 0)) (fun x => γ x 0) (T j))
      (fun x => (s j x, i j x)))
    (hr : ∀ᵐ x ∂P, let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      ∀ m : ℕ, m ≠ 0 → ∀ T s t, (a 0).firstAt (a m) T s t → (a 0).rule (a m) k s t) :
    ∀ᵐ x ∂P, let a := fun m => Passage.ray b.U (z m) (γ x m) k θ;
      ∀ j e, s j x < T j x → (a 0).isolatedIn ((a 0).I ∩ Iic (T j x)) (s j x) →
        (a 0).pos (s j x) ≠ z 0 → Function.Injective (z ∘ i j x) →
        (∀ n, i j x n ≠ 0) → (a 0).approaching (s j x) e (z ∘ i j x) →
        ∀ r u v, s j x ∈ Ioo r u → v ≤ T j x →
          (a 0).earlier v ⊆ insert (z 0) ((a 0).pos '' ((a 0).I ∩ Iic v)) →
          ∀ O ∈ 𝓝 ((a 0).pos (s j x)), ∃ m : ℕ, m ≠ 0 ∧
            ∃ p ∈ Ioo r u, ∃ t ∈ (a m).I, (a m).fresh t ∧ (a 0).pos p = (a m).pos t ∧
              (a m).earlier t ⊆ O ∧ Disjoint ((a m).pos '' ((a m).I ∩ Iio t)) ((a 0).earlier v) ∧
              (a 0).matchedOut (a m) k p t := by
  filter_upwards [countable_trials ht hf T s i hT hi, hr] with x h1 h2
  intro a j e hsT hiso hz hinj hne happ r u v hsru hv hc O hO
  obtain ⟨V, hV, hVO, hVt, hVc⟩ := clear_tube hiso hsru hz hO hv hc
  obtain ⟨m, hm, htr⟩ := h1 j e hsT hiso hz hinj hne happ V hV
  exact ⟨m, hm, trial_trim htr hVO hVt hVc (h2 m hm)⟩

end IGBlueprint.Lib.N27_3
