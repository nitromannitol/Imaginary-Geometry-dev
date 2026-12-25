import IGBlueprint.Lib.N76_5InitSide
import IGBlueprint.Lib.N76_5InitField

/-! What the three lemmas of the initial side agreement share: the initial side, what a chart gives
in coordinates, and the welded disks of the bridge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (sgn pt_continuous pt_injective)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The initial side of the crosscut of a bead. -/
abbrev initSide (B : QuantumBead) (yL yR : ℝ) : Set Sph :=
  connectedComponentIn (overlapLoop B yL yR)ᶜ (pt 0)

/-! ### What a chart gives in coordinates -/

section Coord

variable {γ T : ℝ} {D' D : BeadSequence} {E : ℕ → QuantumBead} {A B : Curve} {m n : ℕ}
  {yL yR : ℝ} {f : SphereMap}

theorem side_isOpen (S : SideChart γ T D' E A D B m yL yR f n) :
    IsOpen (pt ⁻¹' initSide (E m) yL yR) := S.unif.1.1.preimage pt_continuous

theorem side_zero (S : SideChart γ T D' E A D B m yL yR f n) :
    pt 0 ∈ initSide (E m) yL yR :=
  mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 S.unif.1.2.nonempty)

theorem side_ne_pole (S : SideChart γ T D' E A D B m yL yR f n) {z : ℂ}
    (hz : pt z ∈ initSide (E m) yL yR) : f (pt z) ≠ pole :=
  fun e => S.pole (e ▸ S.unif.2.2.1.mapsTo hz)

theorem side_diff (S : SideChart γ T D' E A D B m yL yR f n) :
    DifferentiableOn ℂ (localCoord f) (pt ⁻¹' initSide (E m) yL yR) :=
  fun z hz => (S.unif.2.2.2.2 z hz (side_ne_pole S hz)).differentiableWithinAt

theorem side_inj (S : SideChart γ T D' E A D B m yL yR f n) :
    InjOn (localCoord f) (pt ⁻¹' initSide (E m) yL yR) := by
  intro z hz w hw e
  have h : f (pt z) = f (pt w) := by
    rw [← pt_value (side_ne_pole S hz), ← pt_value (side_ne_pole S hw)]
    exact congrArg pt e
  exact pt_injective (S.unif.2.2.1.injOn hz hw h)

theorem side_coord_ne_zero (S : SideChart γ T D' E A D B m yL yR f n) {z : ℂ}
    (hz : pt z ∈ initSide (E m) yL yR) (hz0 : z ≠ 0) : localCoord f z ≠ 0 := by
  intro e
  refine hz0 (pt_injective (S.unif.2.2.1.injOn hz (side_zero S) ?_))
  rw [S.zero, ← pt_value (side_ne_pole S hz)]
  change pt (localCoord f z) = pt 0
  rw [e]

end Coord

/-- The welded disks of the bridge, read through the diagonal sphere. -/
structure Bridge (T : ℝ) (D' : BeadSequence) (E : ℕ → QuantumBead) (A : Curve) (n₁ : ℕ) where
  M : Maps (diag D' E T n₁) A
  P : PastData (diag D' E T n₁) M {n | (diag D' E T n₁ n).1 ∈ Ioo 0 T}
  field : ∀ n, (D' n).1 ∈ Ioo 0 T → (E n).field = (D' n).2.field
  start : A.start = pt 0

end IGBlueprint.Lib.N76_5Tail.Init
