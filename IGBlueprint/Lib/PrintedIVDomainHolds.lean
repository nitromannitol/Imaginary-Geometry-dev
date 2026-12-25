import IGBlueprint.Lib.PrintedIV17Holds
import IGBlueprint.Lib.PrintedP4Closed
import IGBlueprint.Lib.PrintedP4LawDomainNarrow

/-!
# IG IV, Theorems 1.7 and 1.8 in a simply connected domain

The statements in the half-plane are proved, so the domain forms need no premise.

* `flow_line_interaction_domain_holds`: Theorem 1.7, the interaction rule.
* `commutation_domain_narrow_holds`: Theorem 1.8, outside the pairs of boundary starts with a wide angle gap.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Domain

/-- **IG IV, Theorem 1.7**, interaction, in a simply connected domain. -/
theorem flow_line_interaction_domain_holds (c : Chart) (hc : c.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A) (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P,
      -- first contacts
      (∀ T s t, (A ω).firstAt (B ω) T s t → (A ω).pos s ∈ H → (A ω).rule (B ω) k s t) ∧
      -- fresh visits
      (∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t) ∧
      -- every common point, two lines from inside
      (s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t) ∧
      -- at most one crossing
      (s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1) ∧
      -- one angle: a shared stretch is not left
      (θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
        ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
          v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
          ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
            ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V) :=
  flow_line_interaction_domain Assembly.flow_line_interaction_halfPlane c hc P k hk b hb h hm hlaw s₁ s₂ θ₁ θ₂ A B hA hB

/-- **IG IV, Theorem 1.8** in a simply connected domain, outside the wide gaps between boundary lines. -/
theorem commutation_domain_narrow_holds : CommutationDomainNarrow :=
  commutation_domain_narrow theorem_1_8_holds.2

end IGBlueprint.PrintedIV.Domain
