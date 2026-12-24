import IGBlueprint.Lib.N11_4TrimBarrier
import IGBlueprint.Lib.N11_4TrimAlt
import IGBlueprint.Lib.N11_4RtmWrd

/-!
# Node 11.4, redrawing: the far tail of a labelled flank stays on its own side

The common input of `SideOrder .redraw` and `TailsOffWall .redraw`.  **Open**: this file only states it.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real unitInterval ComplexConjugate

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **Open.**  Everything is read in the coordinates turned to the end, and `r` is the radius of the level
`D₀ + off + 10 L` at which the far tails of labelled flanks stop.  There is a path `η` in the half plane, from the
circle of radius `r` to infinity, outside the disc and off both flanks (the end of `tw_barrier`), such that the
far tail of each labelled flank stays outside the disc in the closed half plane and ends, at `q`, on the side of
`η` of its own wall: the argument of `q` is larger than that of `η 0` on the side of the negative half line, and
smaller on the other side. -/
def FarTailOwnSide : Prop :=
  ∀ (J₀ J₁ : Junction) (x : MidChord) (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ),
    J₀.OK → J₀.e ≠ J₁.e → x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x → J₀.FarArc .redraw →
    ∀ r : ℝ, r = Real.exp (-(x.D₀ + ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L + 10 * J₀.L)) →
    ∃ η : ℝ → ℂ, ContinuousOn η (Ici 0) ∧ ‖η 0‖ = r ∧ (∀ w, 0 ≤ w → 0 < (η w).im) ∧
      (∀ w, 0 < w → r < ‖η w‖) ∧ Tendsto (fun w => ‖η w‖) atTop atTop ∧
      (∀ w, 0 ≤ w → ∀ sd : Side, J₀.e.turn (pt (η w)) ∉ (x.c sd).trace) ∧
      ∀ (sd : Side) (P : Piece), J₀.flank .redraw sd = some P →
        ∃ q : ℂ, J₀.e.turn (farTail J₀ .redraw (x.c sd) x.D₀ sd P).finish = pt q ∧ ‖q‖ = r ∧
          (∀ p ∈ (farTail J₀ .redraw (x.c sd) x.D₀ sd P).trace,
            ∃ z : ℂ, J₀.e.turn p = pt z ∧ 0 ≤ z.im ∧ r ≤ ‖z‖) ∧
          (J₀.e.turn '' sd.physicalRay = realPt '' Iio 0 → Complex.arg (η 0) < Complex.arg q) ∧
          (J₀.e.turn '' sd.physicalRay ≠ realPt '' Iio 0 → Complex.arg q < Complex.arg (η 0))

end IGBlueprint.Lib.N11_4
