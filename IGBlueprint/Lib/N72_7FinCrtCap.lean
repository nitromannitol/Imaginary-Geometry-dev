import IGBlueprint.Lib.N72_7FinCrtEnd
import IGBlueprint.Lib.N72_3FinPai
import IGBlueprint.Lib.N72_3FinRnn

/-!
# Node 72.7, `CornerStep` in two parts

* `WallStep` (deterministic): the start of the lap is a real point, and the left bank does not meet the circle shortly before it.
* `CapStep` (random): the corner, if the bank does not meet the circle shortly before.
`cornerStep_of : WallStep → CapStep → CornerStep`, and with `criticalStep_of` the target: `criticalStep_of_parts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good)

/-- The bank does not meet the circle shortly before the time `t`. -/
def FreeBefore (B : Curve) (t : ℝ) : Prop := ∃ l ∈ Ioo (0 : ℝ) t, ∀ u ∈ Ico l t, B.run u ∉ range realPt

/-- **The wall is free** (deterministic). -/
def WallStep : Prop := ∀ p x, Fit p → p.c = crit p.K → Good p x.1 → shape p x (banks p x) → ∀ (S : WalkTests) (d : ConeCollision), Cur p S x d →
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → (∃ t₀ : ℝ, d.lap.start = realPt t₀) ∧ FreeBefore (banks p x .left) t

/-- **The corner below a free wall** (random). -/
def CapStep : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S S' : WalkTests, Full (dual p.K) S → Full (dual p.K) S' → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → Good p x.1 → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t₀ : ℝ, (banks p x .left).run t = d.lap.start → d.lap.start = realPt t₀ → FreeBefore (banks p x .left) t →
      ∃ Φ U a h G, Corner p S' x (banks p x .left) t t₀ Φ U a h G

/-- **The corner from the two parts.** -/
theorem cornerStep_of (h1 : WallStep) (h2 : CapStep) : CornerStep := by
  intro p hp hc S S' hS hS'
  filter_upwards [h2 p hp hc S S' hS hS', N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hg hf hs d hd t ht e
  obtain ⟨⟨t₀, h3⟩, h4⟩ := h1 p x hp hc (hg hf) hs S d hd t ht e
  exact ⟨t₀, h3, hx hf (hg hf) hs d hd t ht t₀ e h3 h4⟩

/-- **`CriticalStep` from the two parts.** -/
theorem criticalStep_of_parts (h1 : WallStep) (h2 : CapStep) : CriticalStep := criticalStep_of (cornerStep_of h1 h2)

end IGBlueprint.Lib.N72_7Fin
