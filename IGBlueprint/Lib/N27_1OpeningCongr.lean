import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.InteriorTests

/-! Node 27.1 (board draft, igc-c2): **the cap read sees the opening only through `(a.w, a.total, z)`.**

`Opening.fromExit N p s` reads two things: the edge curve, through `o.inv` and `o.exitClock`, and
the field, through `o.f` and `o.windowTerm`. These depend on the opening only through
`cis a.w` and `z` (for `f`, `inv`, `exitClock`, `toEdge`), plus the real `a.w` and the total
weight `a.total` (for `windowTerm`, via `sameBranch` and `strength`). The force-point position
`v`, which is `−V s` in `e.lifted ρ s`, is not read (`fromExit_congr`).

So at a stop the chart and the additive term of the cap read are functions of the real tip angle
`w = −U s` alone (`fromExit_state`, with `stateOpening w ρ z R x` and any force position). The tip
angle is read from the prefix curve (`TipReader.recovers_lifted_w`, for `s ≥ 0`). Only the cap
decoder needs the force angle `X`, through the word class; that is the `ℝ` component of the
`capStepDecoderX` state. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace OpeningCongr

variable {o o' : Opening}

theorem poleImage_congr (hw : cis o.a.w = cis o'.a.w) (hz : o.z = o'.z) :
    o.poleImage = o'.poleImage := by
  unfold Opening.poleImage
  rw [hw, hz]

theorem f_congr (hw : cis o.a.w = cis o'.a.w) (hz : o.z = o'.z) : o.f = o'.f := by
  funext u
  unfold Opening.f
  rw [poleImage_congr hw hz, hz]

theorem inv_congr (hw : cis o.a.w = cis o'.a.w) (hz : o.z = o'.z) : o.inv = o'.inv := by
  funext u
  unfold Opening.inv
  rw [poleImage_congr hw hz, hz]

theorem exitClock_congr (hw : cis o.a.w = cis o'.a.w) (hz : o.z = o'.z) (N : Nest) :
    o.exitClock N = o'.exitClock N := by
  funext r
  unfold Opening.exitClock
  rw [inv_congr hw hz]

theorem toEdge_congr (hw : cis o.a.w = cis o'.a.w) (hz : o.z = o'.z) (N : Nest) :
    o.toEdge N = o'.toEdge N := by
  funext r
  unfold Opening.toEdge
  rw [exitClock_congr hw hz, inv_congr hw hz]

theorem windowTerm_congr (hw : o.a.w = o'.a.w) (hz : o.z = o'.z) (ht : o.a.total = o'.a.total)
    (N : Nest) (q b : ℝ) : o.windowTerm N q b = o'.windowTerm N q b := by
  funext u
  unfold Opening.windowTerm CircleWord.strength
  rw [f_congr (congrArg cis hw) hz, hw, ht]

/-- **The cap read does not see the force-point position.** -/
theorem fromExit_congr (hw : o.a.w = o'.a.w) (hz : o.z = o'.z) (ht : o.a.total = o'.a.total)
    {U : Window} (N : Nest) (p : Seed) (s : ℝ) (y : ExitPair U) :
    o.fromExit N p s y = o'.fromExit N p s y := by
  simp only [Opening.fromExit, f_congr (congrArg cis hw) hz, windowTerm_congr hw hz ht,
    toEdge_congr (congrArg cis hw) hz]

/-- The opening built from the real tip angle alone (force position `0`, weight `ρ`). -/
def stateOpening (w ρ : ℝ) (z : ℂ) (R x : ℝ) : Opening := ⟨CircleWord.reciprocal w 0 ρ, z, R, x⟩

/-- **At a stop, the cap read of the true opening is the read of the state opening.** -/
theorem fromExit_state (e : PlaneRay) (ρ s : ℝ) (z : ℂ) (R x : ℝ) {U : Window} (N : Nest)
    (p : Seed) (t : ℝ) (y : ExitPair U) :
    (⟨e.lifted ρ s, z, R, x⟩ : Opening).fromExit N p t y =
      (stateOpening (-e.U s) ρ z R x).fromExit N p t y := by
  refine fromExit_congr rfl rfl ?_ N p t y
  show (CircleWord.reciprocal (-e.U s) (-e.V s) ρ).total = (CircleWord.reciprocal (-e.U s) 0 ρ).total
  rw [PlaneTurn.total_reciprocal, PlaneTurn.total_reciprocal]

end OpeningCongr

end IGBlueprint.Lib.N27_1
