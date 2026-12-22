import IGBlueprint.Lib.N27_3FinFibr
import IGBlueprint.Lib.N27_3K1

/-!
# Node 27.3: what holds almost surely for one stopped ray of a family

`stage_law`: the law of the exit stage of a ray and its own field. `stage_facts`: the reader, the new tip and
the geometry for one ray of a family in a proper window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N22_1Fin (Good Adm)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray}

/-- **The law of the exit stage of a ray with its own field.** -/
theorem stage_law (hk : flowing k) (hp : Dom U m) (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ) :
    HasLawOn P (fun x => (γ x n, moveField (around U z) z (θ * chi k) (h x)))
        (exitJoint (.flow k 0 0) (fun w => m (w + z) + θ * chi k) (exhauster (around U z) n) (around U z)) ∧
      properData (around U z) (fun w => m (w + z) + θ * chi k) ∧
      exitWindow (exhauster (around U z) n) (around U z) := by
  have hE := laws_around hk hp hs.1 (θ * chi k)
  have hlaw := sample_law hp.2.2.1 hs
  refine ⟨?_, hE.data, (hE.ex.1 n).1⟩
  have h2 := hE.max.2.2 n
  have h3 := hlaw.2
  change P.map (fun x => (γ x, moveField (around U z) z (θ * chi k) (h x))) =
    maximal _ (around U z) (fun w => m (w + z) + θ * chi k) at h3
  have h4 : AEMeasurable (fun x => (γ x, moveField (around U z) z (θ * chi k) (h x))) P := hlaw.1
  rw [← h3] at h2
  refine ⟨h2.1.comp_aemeasurable h4, ?_⟩
  rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 h4]
  rfl

/-- The reading functions of a stopped ray. -/
theorem stage_facts (hk : flowing k) (hp : Dom U m) (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ)
    (σ : ℝ) :
    ∃ Ψ : Rat3 → Rat3 → (ℝ × PlaneRay) × (Ix → ℝ) → Cd, (∀ F₁ F₂, Measurable (Ψ F₁ F₂)) ∧ ∀ᵐ x ∂P,
      γ x n ∈ Good ∧ (γ x n).geometricTo ((γ x n).exitTime (exhauster (around U z) n)) ∧
      (γ x n).η ((γ x n).exitTime (exhauster (around U z) n)) ∉ points (exhauster (around U z) n) ∧
      (σ ≤ (γ x n).exitTime (exhauster (around U z) n) → New (γ x n) σ) ∧
      ∀ F₁ F₂ : Rat3, points (Bq F₂) ⊆ points (around U z) →
        Ready (exhauster (around U z) n) (Seed.flow k 0 0).ρ (points (Bq F₁)) (points (Bq F₂)) (γ x n)
          (capT (exhauster (around U z) n) σ (γ x n)) →
        cod (γ x n).η (capT (exhauster (around U z) n) σ (γ x n)) (points (Bq F₁)) =
          Ψ F₁ F₂ (rcdAt (capT (exhauster (around U z) n) σ) (γ x n),
            readF (around U z) (points (Bq F₂)) ((γ x n).trace (capT (exhauster (around U z) n) σ (γ x n)))
              (moveField (around U z) z (θ * chi k) (h x))) ∧
        Reads k (around U z) (exhauster (around U z) n) (γ x n) (capT (exhauster (around U z) n) σ (γ x n))
          (points (Bq F₁)) (points (Bq F₂))
          (fun s => Ψ F₁ F₂ (rcdAt (capT (exhauster (around U z) n) σ) (γ x n), s)) := by
  obtain ⟨hl, hd, hW⟩ := stage_law hk hp hs n
  set V := around U z
  set W := exhauster V n
  have hWV : W ≤ V := subset_closure.trans hW.2.2.2
  have hR : ∀ F₁ F₂ : Rat3, ∃ Φ : (ℝ × PlaneRay) × (Ix → ℝ) → Cd, Measurable Φ ∧
      ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun w => m (w + z) + θ * chi k) W V, points (Bq F₂) ⊆ points V →
        Ready W (Seed.flow k 0 0).ρ (points (Bq F₁)) (points (Bq F₂)) x.1 (capT W σ x.1) →
        cod x.1.η (capT W σ x.1) (points (Bq F₁)) =
          Φ (recT W σ x, readF V (points (Bq F₂)) (x.1.trace (capT W σ x.1)) x.2) ∧
        Reads k V W x.1 (capT W σ x.1) (points (Bq F₁)) (points (Bq F₂)) fun s => Φ (recT W σ x, s) := by
    intro F₁ F₂
    by_cases hF : points (Bq F₂) ⊆ points V
    · obtain ⟨Φ, h1, h2⟩ := reader hk hd hW hWV σ (Bq F₁).isOpen (Bq F₂).isOpen hF
      exact ⟨Φ, h1, h2.mono fun x hx _ => hx⟩
    · exact ⟨fun _ _ => False, measurable_const, ae_of_all _ fun x h => absurd h hF⟩
  choose Ψ hΨ hΨe using hR
  refine ⟨Ψ, hΨ, ?_⟩
  obtain ⟨-, -, -, hadm, -, -⟩ := own_law hk hd hW σ
  have h5 : ∀ᵐ x ∂exitJoint (Seed.flow k 0 0) (fun w => m (w + z) + θ * chi k) W V, x.1.η (x.1.exitTime W) ∉ points W :=
    hadm.mono fun x hx => hx.1.1.1
  have h1 := hadm.and (h5.and ((ae_new hk hd hW σ).and (ae_all_iff.2 fun F₁ => ae_all_iff.2 fun F₂ => hΨe F₁ F₂)))
  rw [← hl.2] at h1
  filter_upwards [ae_of_ae_map hl.1 h1] with x ⟨h2, h6, h3, h4⟩
  exact ⟨h2.1.good, h2.1.2.1.1, h6, h3, h4⟩

end IGBlueprint.Lib.N27_3Fin
