import IGBlueprint.Lib.N77_5FinPrdFlwOne
import IGBlueprint.Lib.N77_5FinPrdFlwCnd

/-!
# 77.5, the law given the first path: assembly

`firstLaw_of`: `FirstLaw` from the five geometric parts of `N77_5FinPrdFlwPts`. The ends and the law of the pockets are read on one first
path which has a big lens. If there is none, nothing is claimed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd

/-- What is known of almost every first path `X` and the law `M` of the second one. -/
structure Fib (p : PairParameters) (A D X : Curve) (M : Measure Curve) : Prop where
  prob : IsProbabilityMeasure M
  comp : pairComponents p X M
  keep : ∃ (j : ℤ) (Y : Curve), keepsStubs A D j (X, Y)

theorem firstLaw_of (s1 : EndStep) (s2 : RestStep) (s3 : MoveStep) (s4 : CutStep) (s5 : GlueStep) : FirstLaw := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  have : IsProbabilityMeasure P := hP.1
  have h1 := cond_data P hP.2.2.1 (fun X => retainedPair X s t) {X | singleEnds X s t} hm hn K hK
  filter_upwards [h1, hkeep] with w hw hk hd
  generalize invertedReverse w.2.1 = D at *
  generalize w.1 = A at *
  generalize w.2.2 = j at *
  generalize hμ : K w = μ at *
  have : IsProbabilityMeasure μ := by rw [← hμ]; infer_instance
  obtain ⟨κ, hκ, hκc⟩ := hw
  have hF : ∀ᵐ X ∂μ.map Prod.fst, Fib p A D X (κ X) := by
    filter_upwards [hκc, hκ.2.2.2.1, ae_given hκ (Q := fun X Y => keepsStubs A D j (X, Y)) hk] with X a1 a2 a3
    exact ⟨a2, a1, j, a3.exists⟩
  by_cases hex : ∃ X l, Fib p A D X (κ X) ∧ FreeMid A D X ∧ BigLens A X l
  · obtain ⟨X₀, l₀, f0, m0, b0⟩ := hex
    have := f0.prob
    refine ⟨lensMap l₀ (pt 0), lensMap l₀ pole, (κ X₀).map fun Y => Y.pocketPart (lensMap l₀ (pt 0)) (lensMap l₀ pole), ?_, κ, hκ, ?_⟩
    · infer_instance
    · filter_upwards [hF] with X f1 m1 l b1
      have := f1.prob
      exact law_of s1 s2 s3 s4 s5 hp hd ⟨m1, f1.keep⟩ ⟨m0, f0.keep⟩ f1.comp f0.comp b1 b0 rfl rfl
  · refine ⟨pt 0, pole, 0, inferInstance, κ, hκ, ?_⟩
    filter_upwards [hF] with X f1 m1 l b1
    exact absurd ⟨X, l, f1, m1, b1⟩ hex

end IGBlueprint.Lib.N77_5FinPrd.Flw
