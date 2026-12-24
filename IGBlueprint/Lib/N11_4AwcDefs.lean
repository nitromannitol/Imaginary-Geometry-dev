import IGBlueprint.Lib.N11_4ArbDefs

/-!
# Node 11.4, the arrival at the shapes `redraw` and `walk s`: the text of B5 with two more hypotheses

TEXT CHANGE. `N11_4Arb.ChartStepB` is false: its conclusion `ChartB` is right as it stands, but two things
which the labels give are missing among the hypotheses.

* `SlitIn`: the slit lies in the closed half plane. A slit which goes below the line and comes up again leaves a piece of the line on the
  boundary of the domain which is neither on a bank nor in `offB J Z` (`ChartB.middle`).
* `SplitB`: `FlanksA.split` with one more clause: in the window the central part of a flank with a shield is off the shore of the other side.
  If the two flanks may touch in the window, one side of the chart changes from one flank to the other (`ChartB.outer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awc

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit)

/-- The slit lies in the closed half plane. -/
def SlitIn (J : Junction) (x : ArrChord) : Prop := (x.key J .redraw).2.trace ⊆ closure half

/-- `FlanksA.split`, and in the window the central part (after the time `s`) is off the shore of the other side. -/
def SplitB (J : Junction) (Z : Set Sph) (x : ArrChord) : Prop :=
  ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (g : ℝ → Sph) (s τ : ℝ), 0 ≤ s ∧ s ≤ τ ∧ τ ≤ 1 ∧
    ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J (dep x) t ∧
    g '' Icc 0 τ = bar J (x.key J .redraw) t ∧ g 0 = J.e.turn (pt 0) ∧ (∀ u ∈ Icc 0 s, g u ∈ J.e.near (-(5 * J.L))) ∧
    (∀ u ∈ Icc s 1, g u ∈ Z ∨ g u ∉ J.e.near (-(14 * J.L))) ∧
    ∀ u ∈ Icc s 1, g u ∈ Win J → g u ∉ shoreOf J (x.key J .redraw) t.opp

/-- **B5, corrected**: `N11_4Arb.ChartStepB` with `SlitIn` and `SplitB`. -/
def ChartStepC : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ r : Side → ℝ, (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x →
    SlitA J (x.key J .redraw) → RestA J x → SlitIn J x → SplitB J Z x →
      ∀ U, DomB J S (x.key J .redraw) U → ∃ (a : ChordData) (b ℓ m : Side → ℝ), ChartB J Z r (x.key J .redraw) U a b ℓ m

end Lib.N11_4Awc
end IGBlueprint
