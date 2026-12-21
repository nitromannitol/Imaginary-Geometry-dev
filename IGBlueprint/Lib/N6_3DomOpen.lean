import IGBlueprint.Lib.N6_3Dom
import IGBlueprint.Lib.N6_3OpeningLaunch

/-!
# Node 6.3: domination with the opening comparison discharged

IG.tex 2372: "By the opening comparison and Theorem 3.2 it is null for the terminal germ of an
adjacent `(u,v)` chord from any fixed real `y` to infinity."

`N6_3Dom` takes the opening comparison `OpeningNull k u v` as a hypothesis. The lead's
`N6_3OpeningLaunch.opening_null` proves it for `0 < k`, `-2 < u`, `-2 < v`. This file removes the
hypothesis from the two results of `N6_3Dom`.

* `openingNull`: `OpeningNull k u v` on the admissible range.
* `adj_null_from_open`: `N6_3Dom.adj_null_from` without `hopen`.
* `dom_altered_open`: `N6_3Dom.dom_altered` without `hopen`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N6_3DomOpen
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N6_3Interval IGBlueprint.Lib.N6_3Dom

/-- **The opening comparison** on the admissible range. -/
theorem openingNull {k u v : ℝ} (hk : 0 < k) (hu : -2 < u) (hv : -2 < v) :
    OpeningNull k u v :=
  N6_3OpeningLaunch.opening_null hk hu hv

/-- **The adjacent chord from `y` charges no null terminal germ set** of the reference. -/
theorem adj_null_from_open {k L R : ℝ} (hk : 0 < k) (hL : -2 < L) (hR : -2 < R)
    (hrev : (adjLaw k L R).map Curve.rev = N6_3.termRef k R L)
    (y : ℝ) {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G) (h0 : N6_3.termRef k R L G = 0) :
    chordal k (Word.adjacent L R) {c | (c.map (translate y)).rev ∈ G} = 0 :=
  adj_null_from hrev (openingNull hk hR hL) y hG h0

/-- **Domination of the line from `y` in the altered field**, with the opening comparison
discharged. -/
theorem dom_altered_open {k : ℝ} (hk : 0 < k)
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped k w) (L.stopped k v))
    {w : Word} {M y e : ℝ} (hM : ∀ x ∈ w.marks, |x| < M) (hy : M + 1 < y) (he : 0 < e)
    (he1 : e < 1) (hL : -2 < w.total .left) (hR : -2 < w.total .right)
    (hrev : (adjLaw k (w.total .left) (w.total .right)).map Curve.rev =
      N6_3.termRef k (w.total .right) (w.total .left))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → Curve}
    (hBm : AEMeasurable (fun ω => (B ω).map (translate (-y))) P)
    (hBlaw : P.map (fun ω => (B ω).map (translate (-y))) =
      chordal k ((N7_1H.stepsOf k (pairWord w (y - e) y
        (-2 - w.total .left - w.total .right))).word k y 0))
    {G : Set Curve} (hG : N6_3.Germ N6_3.stubSeq G)
    (h0 : N6_3.termRef k (w.total .right) (w.total .left) G = 0) :
    P ({ω | ∃ n : ℕ, (B ω).map (translate (-y)) ∈ MissS (Strip (-M - y) (-e) (N6_3.rad n))} ∩
      (fun ω => (B ω).rev) ⁻¹' G) = 0 :=
  dom_altered hk hcomp hM hy he he1 hL hR hrev (openingNull hk hR hL) hBm hBlaw hG h0

end IGBlueprint.Lib.N6_3DomOpen
