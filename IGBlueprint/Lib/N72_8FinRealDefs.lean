import IGBlueprint.Lib.N72_8FinGorHelCor
import IGBlueprint.Lib.N72_8FinHeldDefs

/-!
# Node 72.8: the real points of a bank before the seam (texts of the parts; review FBR8)

The clause at real points stays `SeenP ∨ CorAt` (`HeldC`). Before the seam a bank is at a real point only at a landing on the old lap which lies over the circle.
There a walk must have both sides of the lap in its domain, so the landing is split into two parts:
* `LandCome`: a clear walk runs along the bank up to the landing. The landing itself is in the open set of the walk, so the chart sends a real neighbourhood of it to the circle.
* `LandGo`: such a walk and the bank go on together beyond the landing. This is the step of 62.8 at a contact which lies on the line of the larger field.
* `CopyReal`: at the critical weight the left bank on the copy of the lap is the old right side one turn up.
* `landReal_of`: the three give `LandReal`, for tests below those of `LandGo`.
* `CritCorner`, `critCorner_of`: at the start of the lap at the critical weight the bank is at a corner; this replaces `CritReal`.
* `LookAt`: the weaker clause (a look), typed for the case that only the going on is wanted there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_6Fin (Clear)
open IGBlueprint.Lib.N72_7Fin (Cur seam CornerStep)
open IGBlueprint.Lib.N62_8Fin (Sample)

/-- **The time `t` is a landing of the bank of the side `s` before the seam, at a point over the circle**; `copy` says whether it is on the copy of the lap at the
critical weight (left bank, `y ∈ [0, 1 + foot]`). -/
def RealLand (p : ConeProfile) (x : DiskPair) (d : IGBlueprint.ConeCollision) (s : Side) (t : ℝ) (copy : Prop) : Prop :=
  ∃ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s ∧ t ∈ Ioo (0 : ℝ) c ∧ ∃ y z : ℝ, (banks p x s).run t = d.embed (realPt y) ∧
    (banks p x s).run t = realPt z ∧ (copy ↔ p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot))

/-- **Part 1. A clear walk runs along the bank up to a real landing** (off the copy of the lap). The piece ends at the landing, and its open set has the landing: so the
chart of the walk has both sides of the old lap. -/
def LandCome : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∃ l ∈ Ioo (0 : ℝ) t, Clear p S x (s.θ + π) (banks p x s) l t

/-- **Part 2. A clear walk which runs along the bank up to a real landing goes on along it.** The tests `S₀` are chosen before the sample. -/
def LandGo : Prop := ∀ p, Fit p → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
  ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d s t False → ∀ l ∈ Ioo (0 : ℝ) t, Clear p S x (s.θ + π) (banks p x s) l t →
    ∃ r ∈ Ioo t 1, Clear p S x (s.θ + π) (banks p x s) l r

/-- **Part 3. At the critical weight the left bank is seen at the real points of the copy of the lap.** -/
def CopyReal : Prop := ∀ p, Fit p → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ t ∈ Ioo (0 : ℝ) 1, RealLand p x d .left t True → Seen p S x .left (banks p x .left) t

/-- `LandReal` for the tests below `S₀`. -/
def LandRealOn : Prop := ∀ p, Fit p → ∃ S₀ : WalkTests, Full (dual p.K) S₀ ∧ ∀ S : WalkTests, Full (dual p.K) S → (∀ b u, S b u ⊆ S₀ b u) → AtCur p S fun x d =>
  ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1, (banks p x s).run c = seam d s → ∀ t ∈ Ioo (0 : ℝ) c, ∀ y z : ℝ, (banks p x s).run t = d.embed (realPt y) →
    (banks p x s).run t = realPt z → Seen p S x s (banks p x s) t

/-- **The real landings before the seam** from the three parts. -/
theorem landReal_of (h1 : LandCome) (h2 : LandGo) (h3 : CopyReal) : LandRealOn := by
  intro p hp
  obtain ⟨S₀, hS₀, h2⟩ := h2 p hp
  refine ⟨S₀, hS₀, fun S hS hsub => ?_⟩
  filter_upwards [h1 p hp S hS, h2 S hS hsub, h3 p hp S hS] with x k1 k2 k3 hf hs d hd s c hc ec t ht y z ey ez
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc.2⟩
  by_cases hcp : p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot)
  · obtain ⟨-, rfl, -⟩ := id hcp
    exact k3 hf hs d hd t ht1 ⟨c, hc, ec, ht, y, z, ey, ez, iff_of_true trivial hcp⟩
  · have hR : RealLand p x d s t False := ⟨c, hc, ec, ht, y, z, ey, ez, iff_of_false not_false hcp⟩
    obtain ⟨l, hl, hC⟩ := k1 hf hs d hd s t ht1 hR
    obtain ⟨r, hr, hC'⟩ := k2 hf hs d hd s t ht1 hR l hl hC
    exact ⟨l, hl, r, hr, hC'⟩

/-- **At the critical weight the left bank is at a corner at the start of the lap** (in place of `CritReal`). -/
def CritCorner : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → AtCur p S fun x d =>
  ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start → CorLeft p S x .left (banks p x .left) t

theorem critCorner_of (h : CornerStep) : CritCorner := by
  intro p hp hc S hS
  filter_upwards [h p hp hc S S hS hS] with x k hf hs d hd t ht e
  obtain ⟨t₀, -, Φ, U, a, h', G, hC⟩ := k hf hs d hd t ht e
  exact ⟨rfl, hc, t₀, Φ, U, a, h', G, hC⟩

/-- **The weaker clause: a look at the real time `t`** (the conclusion of `look_at`), for a carrier `C` of the restarts. Two curves with a common past which have it at the end go on
together by `look_go` and `twinStep`. -/
def LookAt (C : Set Sample) (p : ConeProfile) (x : DiskPair) (s : Side) (X : Curve) (t : ℝ) : Prop :=
  ∀ z : ℝ, X.run t = realPt z → ∀ σ : Side, 0 < σ.sign * z → ∀ δ > 0, InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ) →
    ∃ A b G φ a o y ρ ε κ, Look C (dual p.K) s.θ p.coverHeight (base p x (win (H ∩ ball (z : ℂ) δ))) X σ t z A b G φ a o y ρ ε κ

end IGBlueprint.Lib.N72_8Fin
