import IGBlueprint.Lib.N14_1FinTrcBweDefs
import IGBlueprint.Lib.N11_3FinMkv

/-!
# Node 11.4 for models without returns: room at a tame tip, the statements

A chord of the region between a curve `X` and the ray of the side `s` is stopped at a line of its box. The rest of the chord has room in a
fixed tube with three patches: the zone of the box at the tip, a fixed open set in the region of the test, and a last patch without a
condition. A curve which follows the tube is in the region of the test until it has passed a fixed level (`exit`).

The tube with only two patches (the zone at the tip, the region of the test) has no uniform room: beyond the exit level the curve `X` is
arbitrary and can make pockets with narrow mouths.

* `beyondU`: `Tube.beyond` for the stages which occur. For a stage with a driver which is not continuous after the time `t` the images of
  the marks have no meaning, so `Tube.beyond` cannot be proved for words with marks. `N14_1FinTrcRomMkv.lean`: node 11.3 with `beyondU`.
* `RecV Q y`: `y` is an inward chord up to the line `v`, its record is good. `ExtW Q y`: `y` is an outward chord up to the line `w`, its
  lower part is good.
* `RomV`, `RomW`: the room beyond `v` for the inward chords and beyond `w` for the outward chords.
* `RoomVR`, `RoomVL`, `RoomWR`: the cases. The numbers `δ` and the tubes do not depend on the curves and on the words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcRom
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc

attribute [-instance] curveTopology

/-- **Room beyond the arc `c`**, for the stages which occur. -/
def beyondU (T : Tube) (d : ChordData) (r : Side → ℝ) (δ : ℝ) (c : Curve) : Prop :=
  ∀ (a : Stage) (t : ℝ≥0), N11_3Fin.Usable d.w a → SlitMap a t → (a.segment t).map d.f = c → T.room (d.after a t) r δ

/-- **The records.** The path `y` comes from the far end and stops at `v`: from the time `κ` on it is the crossing, read from `w` to `v`. -/
def RecV (Q : Tst) (y : Curve) : Prop := y.finish ∈ Q.E.v ∧ ∃ κ ∈ Icc (0 : ℝ) 1,
  (∀ s ∈ Icc 0 κ, y.run s ∈ Q.R ∧ y.run s ∉ Q.E.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2}) ∧
  (∀ s ∈ Icc κ 1, y.run s ∈ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}) ∧
  ∀ t s : ℝ, κ ≤ t → t ≤ s → s ≤ 1 → y.run t ∈ Q.E.F '' {z ∈ EndBox.frame | z.re < 1 / 4} →
    y.run s ∉ Q.E.F '' {z ∈ EndBox.frame | 3 / 8 < z.re}

/-- **The lower parts.** The path `y` stops at `w`: from the time `κ` on it is the crossing. -/
def ExtW (Q : Tst) (y : Curve) : Prop := y.finish ∈ Q.E.w ∧ ∃ κ ∈ Icc (0 : ℝ) 1,
  (∀ s ∈ Icc 0 κ, y.run s ∈ Q.U ∧ y.run s ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) ∧
  (∀ s ∈ Icc κ 1, y.run s ∈ Q.E.F '' {z ∈ EndBox.frame | |z.im| ≤ 1 / 2 ∧ z.re ∈ Icc 0 2}) ∧
  ∀ t s : ℝ, κ ≤ t → t ≤ s → s ≤ 1 → y.run t ∈ Q.E.F '' {z ∈ EndBox.frame | 15 / 8 < z.re} →
    y.run s ∉ Q.E.F '' {z ∈ EndBox.frame | z.re < 7 / 4}

/-- The partial sums far away: the word has marks only on the side `j`. -/
def one (j : Side) (r : ℝ) : Side → ℝ := fun i => if i = j then r else 0

/-- **The room beyond `v`**, with the exit level `-b`. -/
def RomV (s : Side) (P Q : Tst) (V : Curve → Prop) (a b : ℝ) : Prop := ∃ (T : Tube) (δ : ℝ), 0 < δ ∧ T.valid ∧ T.n = 3 ∧
  (∀ c, T.follows c → ∃ t ∈ Icc (0 : ℝ) 1, low (-b) (c.run t) ∧
    ∀ u ∈ Icc 0 t, c.run u ∈ Q.U ∧ c.run u ∉ Q.E.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re}) ∧
  ∀ X d y, Cur s X → P.good X → V X → InS s X d → d.good → Far (5 * a) d → RecV Q y →
    beyondU T d (one s.opp (d.w.total s.opp)) δ y

/-- **The room beyond `w`**, with the exit level `b`, for the words with the marks at the origin. -/
def RomW (s : Side) (P Q : Tst) (V : Curve → Prop) (b : ℝ) : Prop := ∃ (T : Tube) (δ : ℝ), 0 < δ ∧ T.valid ∧ T.n = 3 ∧
  (∀ c, T.follows c → ∃ t ∈ Icc (0 : ℝ) 1, high b (c.run t) ∧
    ∀ u ∈ Icc 0 t, c.run u ∈ Q.R ∧ c.run u ∉ Q.E.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2}) ∧
  ∀ X d y, Cur s X → P.good X → V X → OutS s X d → d.good → (∀ m ∈ d.w.atSide s, m.1 = 0) → ExtW Q y →
    beyondU T d (one s (d.w.total s)) δ y

/-- The quantifiers of the pictures. -/
def UniR (R : (a θ : ℝ) → Curve → EndBox → (σ : ℝ) → Prop) : Prop :=
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → R a θ (turn e γ) G σ

/-- **Room for the right curve at `v`.** After the exit level `-9 a / 4` use that there is no return to `-3 a / 2`. -/
def RoomVR : Prop := UniR fun a θ Γ G σ => RomV .right (lftT a σ Γ G) (rayT a θ) (RoomP a θ) a (9 * a / 4)

/-- **Room for the left curve at `v`.** After the exit level `-11 a / 8` use that there is no return to `-17 a / 16`. -/
def RoomVL : Prop := UniR fun a θ Γ G σ => RomV .left (rayT a θ) (lftT a σ Γ G) (fun _ => True) a (11 * a / 8)

/-- **Room for the right curve at `w`.** After the exit level `9 a / 4` use that there is no return to `3 a / 2`. -/
def RoomWR : Prop := UniR fun a θ Γ G σ => RomW .right (lftT a σ Γ G) (rayT a θ) (RoomP a θ) (9 * a / 4)

end IGBlueprint.Lib.N14_1FinTrcRom
