import IGBlueprint.Lib.N27_3PersistenceComplete
import IGBlueprint.Lib.N27_3FirstContactComplete
import IGBlueprint.Lib.N27_3Assembly

/-!
# Node 27.3 — Complete End-to-End Assembly (`N27_3Complete`)

Strict standard-only capstone module (zero `sorry`s, acyclic below `IGBlueprint.S27Arrival`)
assembling:
- `ae_firstAt_rule_of_hyps` (`N27_3FirstContactComplete`)
- `ae_persistence_of_hyps` (`N27_3PersistenceComplete`)
- `n27_3_of_pairRule` (`N27_3Assembly`)

into `pairFreshRule_of_hyps` and `n27_3_of_hyps`, matching the exact frozen statement of
`IGBlueprint.n27_3` verbatim while taking `n22_1`, `n24_1`, `n25_1`, `n27_1`, and `n27_4`
explicitly as named premises (so `IGBlueprint/S27Arrival.lean` closes `n27_3` in one line
without any import cycle or frozen edits).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- **Complete `PairFreshRule k` from exact upstream premises `n22_1`, `n24_1`, `n25_1`, `n27_4`**. -/
theorem pairFreshRule_of_hyps (k : ℝ) (hk : flowing k)
    (h22 : N25_1.N22_1Hyp) (h24 : N24_1Hyp) (h25_1 : N25_1Hyp) (h27_4 : N27_4Hyp k) :
    PairFreshRule k := by
  intro Ω _ b P z θ h γ hfam
  filter_upwards [ae_firstAt_rule_of_hyps hk h22 h24 h25_1 h27_4 hfam,
    ae_persistence_of_hyps hk h22 h24 hfam] with x h1 h2
  exact ⟨h1, h2⟩

/-- **Complete Node 27.3 theorem (`n27_3_of_hyps`) matching `IGBlueprint.n27_3` verbatim**:
Takes `n22_1`, `n24_1`, `n25_1`, `n27_1`, and `n27_4` explicitly as named hypotheses. -/
theorem n27_3_of_hyps (k : ℝ) (hk : flowing k)
    (h22 : N25_1.N22_1Hyp) (h24 : N24_1Hyp) (h25_1 : N25_1Hyp)
    (h27_1 : N27_1Hyp k) (h27_4 : N27_4Hyp k) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
      OrdinaryFamily b k P z (fun _ => θ) h γ → denseList b.U (fun i : ℕ => z (i+1)) →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k θ;
        ∀ r u v, r < u → u < v → (r < v ∧ Icc r v ⊆ (a 0).I ∧ ∀ s ∈ Icc r v, (a 0).fresh s) →
          ∀ O ∈ 𝓝 ((a 0).pos r), ∃ i : ℕ, i ≠ 0 ∧
            ∃ s ∈ Ioo r u, ∃ t ∈ (a i).I, ∃ w ∈ (a i).I, t < w ∧ (a i).earlier t ⊆ O ∧
              (a 0).agreesOn (a i) k s v t w ∧ (t < w ∧ Icc t w ⊆ (a i).I ∧ ∀ s' ∈ Icc t w, (a i).fresh s') ∧
              Disjoint ((a i).pos '' ((a i).I ∩ Iio t)) ((a 0).earlier v)) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t :=
  n27_3_of_pairRule k hk h22 h27_1 (pairFreshRule_of_hyps k hk h22 h24 h25_1 h27_4)

end IGBlueprint.Lib.N27_3
