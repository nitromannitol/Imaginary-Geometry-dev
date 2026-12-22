import IGBlueprint.Lib.N27_1ForceBarrier
import IGBlueprint.Lib.N27_1ChordalSimple
import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1 (board draft, igc-c2): **the inputs taken from the original 23.1 (premise `H23`).**

* `ae_ordinaryTo`: clause 2, `ordinaryTo` up to the exit time under the exit law. This is the
  `h23` input of `ForceBarrier.ae_stops_mem_event`.
* `ae_chordal_simple_one`: clause 3, chordal simplicity for one-force-point words.
* `ae_allSimple_wall`: hsimp₂ of `RouteFresh` for the one-force wall word `ρ = k − 4`, for
  `k ∈ (2, 4)`, where its seed is good. For `k ≤ 2` the weight is `≤ −2`, outside 23.1
  (MATH QUESTION 27.1-a). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace H23Use

theorem ae_ordinaryTo (h23 : H23) {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window}
    {m : ℂ → ℝ} (hm : properData U m) (hV : exitWindow V U) :
    ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V) :=
  (h23 p hp hq).2.1 U V m hm hV

theorem ae_chordal_simple_one (h23 : H23) {p : Seed} (hp : p.good) (hq : p.q < 4) (s : Side)
    {x : ℝ} (hx : x ∈ insert (0 : ℝ) s.ray) :
    ∀ᵐ c ∂chordal p.q (.one s x p.ρ), c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0}) :=
  ((h23 p hp hq).2.2.1 s x hx).1

/-- **hsimp₂ for the wall word from 23.1**, for `k ∈ (2, 4)`. -/
theorem ae_allSimple_wall (h23 : H23) {k : ℝ} (hk : flowing k) (hk2 : 2 < k) (s : Side) {x : ℝ}
    (hx : x ∈ insert (0 : ℝ) s.ray) (hw : (Word.one s x (k - 4)).ordered)
    {X₂ : Stage × HField → ℕ → Curve × ℤ} {t : Stage × HField → ℕ → ℝ}
    (hX : ∀ᵐ y ∂coupled k (.one s x (k - 4)),
      ∀ n, 0 < t y n ∧ t y n ≤ 1 ∧ (X₂ y n).1 = y.1.path.part 0 (t y n)) :
    ∀ᵐ y ∂coupled k (.one s x (k - 4)), X₂ y ∈ SimpleLink.allSimple :=
  RouteFresh.ae_allSimple_one hk.1 s hw
    (ae_chordal_simple_one h23 (p := ⟨k, k - 4, 0⟩)
      (show (0 : ℝ) < k ∧ (-2 : ℝ) < k - 4 from ⟨hk.1, by linarith⟩) hk.2 s hx) hX

end H23Use

end IGBlueprint.Lib.N27_1
