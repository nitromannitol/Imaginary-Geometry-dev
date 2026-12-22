import IGBlueprint.ContourCells
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N27_1TurnShift
import IGBlueprint.Lib.N34_3_NoiseDefs

/-! Node 34.4, first step of `mark_event`. The disk coverage of the contour (`onDisks`)
fixes the orientation: the mark is on the right exactly when it is the exponential of a
point between the log path of the second ray, one sheet down, and the log path of the
first ray. What is left of `mark_event` is that this is read from the first ray and the
chord of the second ray in the lens at the mark. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N34_3

theorem mark_right_iff {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z w : ℂ)
    (h : Ω → PlaneField) (L R : Ω → Ray) (γ : Ω → Fin 2 → Ray)
    (hae : ∀ᵐ x ∂P, (γ x 0).ground = (L x).ground ∧
      (γ x 0).companion (γ x 1) = ((L x).companion (R x)).addIndex 1)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e) :
    ∀ᵐ x ∂P, (w ∈ points ((ordinaryContour k (h x)).openSide z .right) ↔
      w - z ∈ Complex.exp ''
        (N29_1.upSet (fun t => deck (-1) (Ray.logPath ⊤ (rayB γ x) t)) ∩
          N29_1.downSet (Ray.logPath ⊤ (rayA γ x)))) := by
  filter_upwards [hae, hg] with x hx hgx
  have hB : (fun t => deck (-1) (Ray.logPath ⊤ (rayB γ x) t)) =
      (sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0).pos := by
    funext t
    show deck (-1) (Ray.logPath ⊤ ((γ x 0).companion (γ x 1)) t) =
      deck 0 (Ray.logPath ⊤ ((L x).companion (R x)) t)
    rw [hx.2, N27_1.TurnShift.logPath_addIndex]
    simp only [deck, Int.cast_neg, Int.cast_one, Int.cast_zero]
    ring
  have hA : Ray.logPath ⊤ (rayA γ x) =
      (sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0).pos := by
    funext t
    show Ray.logPath ⊤ (γ x 0).ground t = deck 0 (Ray.logPath ⊤ (L x).ground t)
    rw [hx.1]
    simp [deck]
  have hbij := (hgx .right).1
  have himg := hbij.image_eq
  rw [hB, hA]
  show w ∈ _ ↔ w - z ∈ Complex.exp ''
    ((sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0).gapRegion
      (sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0))
  change (fun u => Complex.exp u + z) ''
    ((sheets (Seed.flow k 0 0) (-π/2) (wallData L R x).2 0).gapRegion
      (sheets (Seed.flow k 0 0) (π/2) (wallData L R x).1 0)) =
    points ((ordinaryContour k (h x)).openSide z .right) at himg
  rw [← himg]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, by rw [← he]; ring⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, by show Complex.exp u + z = w; rw [he]; ring⟩

end IGBlueprint.Lib.N34_4
