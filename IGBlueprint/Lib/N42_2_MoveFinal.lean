import IGBlueprint.Lib.N42_2_Prefix
import IGBlueprint.Lib.N42_2_MoveWord
import IGBlueprint.Lib.N42_2_MoveLaw
/-!
# Node 42.2: the move statement

The two facts of node 35.3 used for the prefix are a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N42_2
open IGBlueprint
open IGBlueprint.Lib

/-- The move statement of node 42.2. -/
theorem move422 (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap) (x : ℝ)
    (hK : 4 < K) (hw : w.legal) (hf : StripChart f U a y) (he : e ∈ frontier half)
    (hne : e ≠ pt 0) (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hj : Junction422 K)
    (hc : ((Base422 K w e).outerSteps K).connectorTo (dual K) x)
    (h353 : ∀ c : Word, c.branching K → ∀ (V : Region) (s t : Sph) (g : SphereMap),
      StripChart g V s t → (∀ d : ℝ, d ≠ 0 → boundaryGraph K c d) ∧
        ∀ v ∈ closure half, ∀ u ∈ closure half, u ≠ v → ∀ᵐ h ∂c.field K,
          agreeToSplit V (g v) (g u) ((targetBranch K c v h).map g)
            ((targetBranch K c u h).map g)) :
    ∃ v : Word, Fits422 K v (M422 K w e x) ∧ ContinuousOn (F422 e x f) (closure half) ∧
      InjOn (F422 e x f) (closure half) ∧
      HasLawOn (w.field K) (H422 K e x) (M422 K w e x).law ∧
      ∀ᵐ h ∂w.field K,
        ((old422 K v (H422 K e x h)).map (F422 e x f)).Prefix (Q422 K w e f h) := by
  obtain ⟨v, hv⟩ := move422_word K w e x hK hw he hne hr
  obtain ⟨hFc, hFi⟩ := move422_chart U a y e f x hf he hne
  exact ⟨v, hv, hFc, hFi, move422_law K w e x hK hw he hne hr,
    move422_prefix K w U a y e f x hK hw hf he hne hr hj hc h353 v hv⟩

end IGBlueprint.Lib.N42_2
