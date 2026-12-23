import IGBlueprint.Lib.N11_4AwtDefs

/-!
# Node 11.4, the arrival at the shapes `redraw` and `walk s`: ALL PARTS IN THE NEW WORDS

The words of `N11_4ArwDefs` with the corrections of `N11_4AwtDefs`: the hull is a set `S` with `HullS J Z S`, chosen before the chord;
what the gates keep off is `offB J Z`, from the level `6L` on; the domain is `DomB J S k U`; the flanks have `EarlyA J V x`.
Unchanged: `Fit`, `Arcs`, `ChdA`, `SeatA`, `FlanksA`, `SlitA`, `RestA`, `ApartA`, `gcut`, and the part B3 `N11_4Arw.SlitStepG`.
B4 is `N11_4Awt.TopStepB`.

In the assembly the order is: `P`, `Z`, `V` (B1, B2), then `S` (B4), then the charts (B6) and the constants of the gates (B7), then the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arb

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

/-- As `N11_4Arw.ChartA`, with the level `6L` in `low` and `middle`: the chart of the alternative domain, scaled at the point `F (-1/2)` of the box. -/
structure ChartB (J : Junction) (Z : Set Sph) (r : Side → ℝ) (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ) : Prop where
  good : a.good
  region : a.region = U
  launch : a.launch = k.2.start
  goal : a.goal = J.e.turn (pt 0)
  word : ∀ s, a.w.atSide s = [(s.sign * b s, r s)]
  unit : ∃ z : ℂ, 0 < z.im ∧ ‖z‖ = 1 ∧ a.f (pt z) = (J.box .free).F.box.F (((-1 / 2 : ℝ)) : ℂ)
  order : ∀ s, 0 < ℓ s ∧ ℓ s ≤ b s ∧ b s ≤ m s
  -- the mark is the last point over the slit or the far levels
  mark : ∀ s, a.f (realPt (s.sign * b s)) ∈ k.2.trace ∪ (Win J)ᶜ
  outer : ∀ s : Side, ∀ y > b s, a.f (realPt (s.sign * y)) ∈ shoreOf J k (arriveSide J.e s) ∧
    a.f (realPt (s.sign * y)) ∉ k.2.trace ∧ a.f (realPt (s.sign * y)) ∈ Win J
  low : ∀ s : Side, ∀ y > m s, a.f (realPt (s.sign * y)) ∈ J.e.near (-(6 * J.L))
  middle : ∀ s : Side, ∀ y ∈ Icc (ℓ s) (m s), a.f (realPt (s.sign * y)) ∈ offB J Z
  -- the two banks of the slit, run through from the tip
  bank : ∀ s : Side, ∀ y ∈ Ico 0 (ℓ s), ∃ t ∈ Ico (0 : ℝ) 1, a.f (realPt (s.sign * y)) = k.2.run t ∧
    (∀ u ∈ Icc 0 t, k.2.run u ∈ Win J) ∧ ∀ y' ∈ Icc 0 y, a.f (realPt (s.sign * y')) ∈ k.2.run '' Icc 0 t
  -- off the slit every point of the window is seen once, and so is the tip
  inj : ∀ u ∈ closure half, ∀ v ∈ closure half, a.f u ∈ Win J → a.f u ∉ k.2.trace → a.f v = a.f u → v = u
  tip : ∀ v ∈ closure half, a.f v = k.2.start → v = pt 0

/-- As `N11_4Arw.PlacedA`, with the hull `S` and with `offB`. Where the gates lie: the core holds all connected sets over `S` which start at the tip, and keeps off all connected sets
over `offB J Z` which reach the line between `ℓ s` and `m s`. -/
structure PlacedB (J : Junction) (Z S : Set Sph) (ℓ m : Side → ℝ) (Q : Partition 2) : Prop where
  holds : ∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → Q.d.f '' Y ⊆ S →
    Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded
  keeps : ∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ s : Side, ∃ y ∈ Icc (ℓ s) (m s), realPt (s.sign * y) ∈ W) →
    Q.d.f '' W ⊆ offB J Z → Disjoint W (fitDom Q)
  rail : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    m s < |y| ∨ (|y| < ℓ s ∧ ∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q)
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common

/-! ### The parts -/

/-- B1. The flanks of a chord at the shape `redraw`. -/
def SeatStepRB : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) → ∃ P Z V : Set Sph, SeatA J P Z ∧
  IsClosed V ∧ Disjoint V Z ∧ ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .redraw r N₀ B₀ → FlanksA J P Z x ∧ EarlyA J V x

/-- B2. The flanks of a chord at the shape `walk s`, seen in the twin. -/
def SeatStepWB : Prop := ∀ J : Junction, J.OK → ∀ s, J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) →
  ∃ P Z V : Set Sph, SeatA (twin J s) P Z ∧ IsClosed V ∧ Disjoint V Z ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J (.walk s) r N₀ B₀ →
      FlanksA (twin J s) P Z ⟨J.deep x.D, x.d, x.c, x.P⟩ ∧ EarlyA (twin J s) V ⟨J.deep x.D, x.d, x.c, x.P⟩

/-- B5. The chart. -/
def ChartStepB : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ r : Side → ℝ, (∀ s, -2 < r s) → ∀ (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x →
    SlitA J (x.key J .redraw) → RestA J x → SidesA J x →
      ∀ U, DomB J S (x.key J .redraw) U → ∃ (a : ChordData) (b ℓ m : Side → ℝ), ChartB J Z r (x.key J .redraw) U a b ℓ m

/-- B6. The charts can be chosen measurably. -/
def MeasStepB : Prop := ∀ J : Junction, Fit J → ∀ (Z S : Set Sph) (r : Side → ℝ), ∃ alt : Key → ChordData, Measurable alt ∧
  ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → DomB J S k U → ChartB J Z r k U a b ℓ m →
    ∃ b' ℓ' m' : Side → ℝ, ChartB J Z r k U (alt k) b' ℓ' m'

/-- B7. The two gates, with constants which do not depend on the key. -/
def GateStepB : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ r : Side → ℝ, ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
  ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → ApartA J k → DomB J S k U → ChartB J Z r k U a b ℓ m →
    ∃ (core : SphereMap) (gate : Fin 2 → Gate),
      (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧ PlacedB J Z S ℓ m ⟨a, core, gate⟩ ∧
      ∀ i, |level (a.f (gate i rCenter))| ≤ H

/-- B8. The later parts of the path and of the flanks do not reach the core. -/
def CutStepB : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomB J S (x.key J .redraw) U → ChartB J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedB J Z S ℓ m Q →
      ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw))

/-- B9. Near the core the region of the chord and the alternative domain agree. -/
def SideStepB : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomB J S (x.key J .redraw) U → ChartB J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedB J Z S ℓ m Q →
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw))) →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J .redraw).f p = Q.d.f q →
        ∀ᶠ z in 𝓝[half] p, (x.zoomed J .redraw).f z ∈ U

/-- B10. Near an arc of the outer tube which follows the chord, the region of the chord is covered by the core. -/
def CoverStepB : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z S : Set Sph, SeatA J P Z → HullS J Z S →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomB J S (x.key J .redraw) U → ChartB J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedB J Z S ℓ m Q → SlitRegions (x.zoomed J .redraw) Q →
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.arrivalArc (c.map (x.zoomed J .redraw).f) →
          ∀ p ∈ (c.map (x.zoomed J .redraw).f).trace, ∀ᶠ z in 𝓝 p,
            z ∈ (x.zoomed J .redraw).region → z ∈ Q.d.f '' Q.common

end Lib.N11_4Arb
end IGBlueprint
