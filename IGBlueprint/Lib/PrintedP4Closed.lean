import IGBlueprint.Lib.PrintedP4Theorem18Two
import IGBlueprint.Lib.PrintedIV19Domain
import IGBlueprint.Lib.PrintedP4CoverHolds

/-!
# IG IV, Theorems 1.8 and 1.9 with the covering of a boundary line put in

The covering of a boundary line by rays is `coverShared_holds`.

* `theorem_1_8_holds`: interior starts, and boundary starts with narrow gaps between boundary lines. The one-sided
  finiteness it uses is `one_sided_ends_many`.
* `theorem_1_9_domain_holds`: at most one crossing in a simply connected domain, outside the pairs of boundary starts
  with a wide angle gap. In the half-plane the statement is `theorem_1_9`, which needs no covering premise; it still has
  `NarrowGap` (angle gap below π) for two starts on the real line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- **IG IV, Theorem 1.8** in the half-plane, outside the wide gaps between boundary lines. -/
theorem theorem_1_8_holds : CommutationInterior ∧ CommutationHalfPlaneNarrow :=
  theorem_1_8_of_two coverShared_holds @one_sided_ends_many

namespace Domain

/-- **IG IV, Theorem 1.9**, at most one crossing, in a simply connected domain, outside the excluded case. -/
theorem theorem_1_9_domain_holds (c : Chart) (hc : c.good) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k)
    (b : Steps) (hb : b.valid) (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage) (hw : NarrowPair s₁ s₂ θ₁ θ₂)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A)
    (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P, ((A ω).crossPairs (B ω)).encard ≤ 1 :=
  theorem_1_9_domain (crossingHalfPlane_of coverShared_holds) c hc P k hk b hb h hm hlaw s₁ s₂ θ₁ θ₂ A B hw hA hB

end Domain

end IGBlueprint.PrintedIV
