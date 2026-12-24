import IGBlueprint.Lib.N11_4ArwDefs

/-!
# Node 11.4, the arrival at the shapes `redraw` and `walk s`: corrected texts for `TopStepG` (B4)

TEXT CHANGE. `N11_4Arw.TopStepG` is false in two places.

* The early part of a flank may cross the tube of the box within the levels beyond `7L` and turn outside `hullA J`. The chord goes round
  this turning point, so the tip and the end need not be joined within `hullA J`. The hull is now a set `S` which is chosen with `P` and `Z`,
  before the chord (`HullS`), and `offA` begins at the level `6L`, since the early flank of a walk may come as near as it likes to `5L`.
* A slit which leaves the closed half plane may let the two flanks meet. Said now is what the design uses: a value on one
  side near the end is not a value on the other side (`SidesA`).

New in the hypotheses is `EarlyA`: before a time `s` a flank with a shield lies in a closed set `V` which is off `Z`; after it, off `hullA J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Awt

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

/-- What the gates have to keep off: as `N11_4Arw.offA`, with the level `6L`. -/
def offB (J : Junction) (Z : Set Sph) : Set Sph := Z ∪ (J.e.near (-(6 * J.L)))ᶜ

/-- A hull which does not depend on the key. It is off `offB J Z`. -/
structure HullS (J : Junction) (Z S : Set Sph) : Prop where
  closed : IsClosed S
  base : hullA J ⊆ S
  low : S ⊆ closure half
  near : S ⊆ J.e.near (-(6 * J.L))
  off : Disjoint S Z

/-- The early part of a flank with a shield, up to the time `s`, is in `V`; then the flank is off the tube and the box. -/
def EarlyA (J : Junction) (V : Set Sph) (x : ArrChord) : Prop :=
  ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (g : ℝ → Sph) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J (dep x) t ∧ g 0 = J.e.turn (pt 0) ∧
    (∀ u ∈ Icc 0 s, g u ∈ V ∧ g u ∈ J.e.near (-(5 * J.L))) ∧ ∀ u ∈ Icc s 1, g u ∉ hullA J

/-- The alternative domain of the key `k`: as `N11_4Arw.DomA`, with the hull `S`. -/
structure DomB (J : Junction) (S : Set Sph) (k : Key) (U : Set Sph) : Prop where
  comp : IsComp (gcut J k)ᶜ U
  inner : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) 0 ∧ |z.im| < 2} ⊆ U
  conn : IsConnected (gcut J k)
  loc : SphereRiemann.LocConn (gcut J k)
  punct : ∀ p ∈ closure U, p ∈ Win J → p ∉ k.2.trace → IsPreconnected (gcut J k \ {p})
  tip : IsPreconnected (gcut J k \ {k.2.start})
  join : ∃ C ⊆ S, IsConnected C ∧ k.2.start ∈ C ∧ J.e.turn (pt 0) ∈ C ∧ C \ {k.2.start, J.e.turn (pt 0)} ⊆ U

/-- A point which is joined to the end along the shore of the side `s`, near the end and off the slit, is not a value of the chord on the
other side. -/
def SidesA (J : Junction) (x : ArrChord) : Prop :=
  ∀ (s : Side) (T : Set Sph), IsPreconnected T → T ⊆ shoreOf J (x.key J .redraw) (arriveSide J.e s) →
    T ⊆ J.e.near (-(6 * J.L)) → Disjoint T (x.key J .redraw).2.trace → J.e.turn (pt 0) ∈ T →
      ∀ p ∈ T, p ≠ J.e.turn (pt 0) → p ∉ bank (x.zoomed J .redraw).f s.opp

/-- **B4, corrected.** -/
def TopStepB : Prop := ∀ J : Junction, Fit J → Arcs J → (∃ c, Uses (J.A.mid J.i) J.e c) → ∀ P Z V : Set Sph, SeatA J P Z →
  IsClosed V → Disjoint V Z → ∃ S : Set Sph, HullS J Z S ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → EarlyA J V x →
      SlitA J (x.key J .redraw) → RestA J x → (∃ U, DomB J S (x.key J .redraw) U) ∧ SidesA J x

end Lib.N11_4Awt
end IGBlueprint
