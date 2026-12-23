import IGBlueprint.Lib.N72_7FinCrtCap

/-!
# Node 72.7, `WallStep`: the repaired text

`WallStep` of `N72_7FinCrtCap` is asked for every sample with `Good`, `shape`, `Cur`. These do not say on which side of the opening the lap ends, and if the start and the end of the
lap are on the same side, the contacts of the right bank just before the end of the lap are copied to contacts of the left bank just before the start.
* `TipSide` (random): at the critical weight the lifted tip at the collision is strictly between the opening and its copy one turn up.
* `WallSide` (deterministic): `WallStep` with this as one more hypothesis.
* `WallAe`: `WallStep` for almost every sample; it is all that `CornerStep` uses.
None of the three is proved here. Proved: `wallAe_of`, `cornerStep_of_ae`, `criticalStep_of_side`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good rad)
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- The lap starts between the opening and its copy one turn up; so it ends strictly on the other side of the opening. -/
def TipIn (p : ConeProfile) (r : Radial) : Prop := (radialCoverTip r.W (T p r)).re ∈ Ioo 0 (2 * π)

/-- **The side of the collision** (random). -/
def TipSide : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → TipIn p r

/-- **The wall is free, if the collision is on the right side** (deterministic). -/
def WallSide : Prop := ∀ p x, Fit p → p.c = crit p.K → Good p x.1 → TipIn p x.1 → shape p x (banks p x) → ∀ (S : WalkTests) (d : ConeCollision), Cur p S x d →
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → (∃ t₀ : ℝ, d.lap.start = realPt t₀) ∧ FreeBefore (banks p x .left) t

/-- **The wall is free, almost surely.** -/
def WallAe : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
  ∀ (S : WalkTests) (d : ConeCollision), Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
    (∃ t₀ : ℝ, d.lap.start = realPt t₀) ∧ FreeBefore (banks p x .left) t

theorem wallAe_of (h1 : TipSide) (h2 : WallSide) : WallAe := by
  intro p hp hc
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp), N72_3Fin.pairStep p hp _ (h1 p hp hc)] with x hg ht hf hs S d hd t h e
  exact h2 p x hp hc (hg hf) (ht hf) hs S d hd t h e

/-- **The corner from the almost sure wall.** (ADAPTED COPY of `cornerStep_of`.) -/
theorem cornerStep_of_ae (h1 : WallAe) (h2 : CapStep) : CornerStep := by
  intro p hp hc S S' hS hS'
  filter_upwards [h2 p hp hc S S' hS hS', h1 p hp hc, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hx hw hg hf hs d hd t ht e
  obtain ⟨⟨t₀, h3⟩, h4⟩ := hw hf hs S d hd t ht e
  exact ⟨t₀, h3, hx hf (hg hf) hs d hd t ht t₀ e h3 h4⟩

/-- **`CriticalStep` from the repaired parts.** -/
theorem criticalStep_of_side (h1 : TipSide) (h2 : WallSide) (h3 : CapStep) : CriticalStep :=
  criticalStep_of (cornerStep_of_ae (wallAe_of h1 h2) h3)

end IGBlueprint.Lib.N72_7Fin
