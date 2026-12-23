import IGBlueprint.Lib.N11_4ArwDes
import IGBlueprint.Lib.N11_4WlkDefs

/-!
# Node 11.4, the arrival at the shapes `redraw` and `walk s`: the cut and the parts

A walk on the side `s` is a redrawn chord with one shield for the junction `twin J s` (`N11_4WlkDefs`), so the parts are stated
once, for a junction with `Fit` and `Arcs`, a chord with `ChdA`, and at the shape `redraw`.

Coordinates: those of the box; the end is `e.turn (pt 0)`, and `e.near (-d)` are the levels up to `d` towards the center.
The key is the pair of the flanks near the end and the SLIT, the path from its tip back to its first visit of the level `20L`.
Cut out are: the outside of the half plane, the levels beyond the window `Win J` (`12L`), the slit, and the near parts of the flanks
with a shield. The alternative domain is the component at the box.

On each side `s` the boundary of the domain is, from the tip on: one bank of the slit (up to `ℓ s`), then something over the closed
set `offA J Z` (up to `m s`), then the flank or the line, down to the end. The mark `b s`, between `ℓ s` and `m s`, is the last point
over the slit or the far levels. `offA J Z` are the levels beyond `5L`, and `Z`: the central parts of the shields and a
neighbourhood of the points where a slit may touch the line. `hullA J` holds the arrival arcs. The two are disjoint,
and a gate on each side separates them. Every constant is chosen before the key.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rdg (bar flk shoreOf)
open IGBlueprint.Lib.N11_4Wlk (Fit twin)

/-! ### What the parts use of the junction and of the chord -/

/-- The central arcs of the box label. They may touch the line on a side without shield. -/
structure Arcs (J : Junction) : Prop where
  compact : compactCurves (J.midK J.i)
  arc : ∀ c ∈ J.midK J.i, c.Simple ∧ OffTube J.e 0 (J.A.mid J.i).broad 1 c ∧ Staged J.e J.L c ∧ Straight (J.A.mid J.i).B c
  line : ∀ c ∈ J.midK J.i, c.start ∈ (J.A.mid J.i).B.v → ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Disjoint c.trace t.physicalRay

/-- The flanks of an arrival chord, as those of a departure. -/
def dep (x : ArrChord) : DepChord := ⟨x.D, x.d, x.c⟩

/-- `ArrChord.OK` at `redraw`, but of the flanks with a shield only that they are chords. -/
structure ChdA (J : Junction) (x : ArrChord) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J .redraw).good
  bounded : (x.zoomed J .redraw).bounded N₀ B₀
  tip : x.d.launch = x.P.finish
  launch : (x.zoomed J .redraw).launch ∈ (J.box .redraw).F.box.v
  goal : (x.zoomed J .redraw).goal = J.e.turn (pt 0)
  central : startIn (J.box .redraw).K J.e (20 * J.L) (15 * J.L) (x.back J .redraw)
  crossing : (x.back J .redraw).through (J.box .redraw).F.box.w ∈ (J.box .redraw).F.K
  first : (x.back J .redraw).trace ∩ (J.box .redraw).F.box.v ⊆ {(x.back J .redraw).start}
  chord : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → halfChord (x.c t)
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (arriveSide J.e s)).trace ∪ x.P.trace
  meets : ((x.zoomed J .redraw).region ∩ (J.box .redraw).F.box.area).Nonempty
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J .redraw).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r s) ∧
    (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  clean : J.Clean (x.zoomed J .redraw)
  path_simple : x.P.Simple
  path_base : x.P.start ∉ half
  tip_off : ∀ t, x.P.finish ∉ (x.c t).trace
  far_off : x.d.f pole ∉ x.P.trace
  center : Disjoint ((J.box .redraw).F.box.fromW (x.back J .redraw)).trace
    ((J.box .redraw).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})

/-! ### The fixed sets -/

/-- The hull: the tube of the box label, the part of the box round the tips and the crossings, and the levels beyond `6L` at the
end, where the tubes of the flanks may meet that of the box. It holds the arrival arcs and what joins the tip to the end. -/
def hullA (J : Junction) : Set Sph :=
  closure (⋃ i ∈ {i : ℕ | i < (J.A.mid J.i).broad.n}, (J.A.mid J.i).broad.patch i ∩ closure half) ∪
    ((J.box .free).F.box.F '' {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2} ∪ closure (J.e.near (6 * J.L)) ∩ closure half)

/-- What the gates have to keep off. -/
def offA (J : Junction) (Z : Set Sph) : Set Sph := Z ∪ (J.e.near (-(5 * J.L)))ᶜ

/-- `P` holds the flanks up to the level `14L`. `Z` holds their central parts there, and all points of the closed half plane near
a point where a central arc of the box label touches the line. -/
structure SeatA (J : Junction) (P Z : Set Sph) : Prop where
  closed : IsClosed P
  low : halfᶜ ⊆ P
  area : Disjoint P (J.box .free).F.box.area
  slits : ∀ c ∈ J.midK J.i, c.start ∈ (J.A.mid J.i).B.v → c.trace ∩ P ∩ J.e.near (-(14 * J.L)) ⊆ halfᶜ
  central : IsClosed Z
  hull : Disjoint Z (hullA J)
  touch : ∃ ρ > (0 : ℝ), ∀ c ∈ J.midK J.i, c.start ∈ (J.A.mid J.i).B.v →
    ∀ p ∈ c.trace, p ∈ closure half → p ∉ half → sBall p ρ ∩ closure half ⊆ Z

/-- What the labels say about the flanks of one chord. `split`: a flank with a shield, as a path from the end: up to the time `s`
it is outside its own box, after `s` it is the central part; the key is its part up to the time `τ`. -/
structure FlanksA (J : Junction) (P Z : Set Sph) (x : ArrChord) : Prop where
  facts : N11_4Rdg.FlankFacts J P (dep x)
  split : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (g : ℝ → Sph) (s τ : ℝ), 0 ≤ s ∧ s ≤ τ ∧ τ ≤ 1 ∧
    ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J (dep x) t ∧
    g '' Icc 0 τ = bar J (x.key J .redraw) t ∧ g 0 = J.e.turn (pt 0) ∧ (∀ u ∈ Icc 0 s, g u ∈ J.e.near (-(5 * J.L))) ∧
    ∀ u ∈ Icc s 1, g u ∈ Z ∨ g u ∉ J.e.near (-(14 * J.L))
  slit : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Disjoint (flk J (dep x) t ∩ Win J) (x.key J .redraw).2.trace

/-! ### The slit and the cut -/

/-- The slit: the first part of a member of the compact family of central arcs, up to the level `20L`. -/
structure SlitA (J : Junction) (k : Key) : Prop where
  fam : ∃ c ∈ J.midK J.i, c.start ∈ (J.A.mid J.i).B.v ∧ k.2 = c.through (extendedLevel J.e (-(20 * J.L))) ∧ k.2.trace ⊆ c.trace
  simple : k.2.Simple
  start : k.2.start ∈ (J.box .free).F.box.v
  finish : k.2.finish ∈ far J
  before : ∀ u ∈ Ico (0 : ℝ) 1, k.2.run u ∈ J.e.near (-(20 * J.L))
  low : Disjoint k.2.trace (closure (J.e.near (5 * J.L)))
  late : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → k.2.run u ∉ Win J → k.2.run v ∉ J.e.near (-(6 * J.L))
  crossing : k.2.through (J.box .free).F.box.w ∈ (J.box .free).F.K
  first : k.2.trace ∩ (J.box .free).F.box.v ⊆ {k.2.start}
  center : Disjoint ((J.box .free).F.box.fromW k.2).trace
    ((J.box .free).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})

/-- How the slit lies in the picture of a chord: `h` is the rest of the path; it does not come back within `6L`. -/
structure RestA (J : Junction) (x : ArrChord) : Prop where
  tip : (x.key J .redraw).2.start = (x.zoomed J .redraw).launch
  rest : ∃ h : ℝ → Sph, ContinuousOn h (Icc 0 1) ∧ h 0 = (x.key J .redraw).2.finish ∧
    (x.key J .redraw).2.trace ∪ h '' Icc 0 1 = arrPath J .redraw x ∧
    (∀ u ∈ Icc (0 : ℝ) 1, h u ∉ J.e.near (-(6 * J.L))) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ (x.key J .redraw).2.trace → h u = (x.key J .redraw).2.finish

/-- In the window the near parts of the flanks with a shield do not meet the slit. -/
def ApartA (J : Junction) (k : Key) : Prop := ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → Disjoint (bar J k t ∩ Win J) k.2.trace

/-- What is cut out of the sphere for the key `k`. -/
def gcut (J : Junction) (k : Key) : Set Sph := halfᶜ ∪ (Win J)ᶜ ∪ k.2.trace ∪ ⋃ t, shoreOf J k t

/-- The alternative domain of the key `k`. -/
structure DomA (J : Junction) (k : Key) (U : Set Sph) : Prop where
  comp : IsComp (gcut J k)ᶜ U
  -- the part of the box before `v`
  inner : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) 0 ∧ |z.im| < 2} ⊆ U
  conn : IsConnected (gcut J k)
  loc : SphereRiemann.LocConn (gcut J k)
  -- off the slit every point of the window is seen once, and so is the tip
  punct : ∀ p ∈ closure U, p ∈ Win J → p ∉ k.2.trace → IsPreconnected (gcut J k \ {p})
  tip : IsPreconnected (gcut J k \ {k.2.start})
  -- the tip and the end are joined within the hull
  join : ∃ C ⊆ hullA J, IsConnected C ∧ k.2.start ∈ C ∧ J.e.turn (pt 0) ∈ C ∧ C \ {k.2.start, J.e.turn (pt 0)} ⊆ U

/-! ### The chart and the gates -/

/-- The chart of the alternative domain, scaled at the point `F (-1/2)` of the box. -/
structure ChartA (J : Junction) (Z : Set Sph) (r : Side → ℝ) (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ) : Prop where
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
  low : ∀ s : Side, ∀ y > m s, a.f (realPt (s.sign * y)) ∈ J.e.near (-(5 * J.L))
  middle : ∀ s : Side, ∀ y ∈ Icc (ℓ s) (m s), a.f (realPt (s.sign * y)) ∈ offA J Z
  -- the two banks of the slit, run through from the tip
  bank : ∀ s : Side, ∀ y ∈ Ico 0 (ℓ s), ∃ t ∈ Ico (0 : ℝ) 1, a.f (realPt (s.sign * y)) = k.2.run t ∧
    (∀ u ∈ Icc 0 t, k.2.run u ∈ Win J) ∧ ∀ y' ∈ Icc 0 y, a.f (realPt (s.sign * y')) ∈ k.2.run '' Icc 0 t
  -- off the slit every point of the window is seen once, and so is the tip
  inj : ∀ u ∈ closure half, ∀ v ∈ closure half, a.f u ∈ Win J → a.f u ∉ k.2.trace → a.f v = a.f u → v = u
  tip : ∀ v ∈ closure half, a.f v = k.2.start → v = pt 0

/-- Where the gates lie: the core holds all connected sets over the hull which start at the tip, and keeps off all connected sets
over `offA J Z` which reach the line between `ℓ s` and `m s`. -/
structure PlacedA (J : Junction) (Z : Set Sph) (ℓ m : Side → ℝ) (Q : Partition 2) : Prop where
  holds : ∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → Q.d.f '' Y ⊆ hullA J →
    Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded
  keeps : ∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ s : Side, ∃ y ∈ Icc (ℓ s) (m s), realPt (s.sign * y) ∈ W) →
    Q.d.f '' W ⊆ offA J Z → Disjoint W (fitDom Q)
  rail : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    m s < |y| ∨ (|y| < ℓ s ∧ ∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q)
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common

/-! ### The parts -/

/-- B1. The flanks of a chord at the shape `redraw`. -/
def SeatStepR : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) → ∃ P Z : Set Sph, SeatA J P Z ∧
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .redraw r N₀ B₀ → FlanksA J P Z x

/-- B2. The flanks of a chord at the shape `walk s`, seen in the twin. -/
def SeatStepW : Prop := ∀ J : Junction, J.OK → ∀ s, J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) →
  ∃ P Z : Set Sph, SeatA (twin J s) P Z ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J (.walk s) r N₀ B₀ →
      FlanksA (twin J s) P Z ⟨J.deep x.D, x.d, x.c, x.P⟩

/-- B3 (as A1). The slit of a chord. -/
def SlitStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ →
  SlitA J (x.key J .redraw) ∧ RestA J x

/-- B4 (as A2 and R2). Plane topology of the domain; and the two flanks meet only at the end. -/
def TopStepG : Prop := ∀ J : Junction, Fit J → Arcs J → (∃ c, Uses (J.A.mid J.i) J.e c) → ∀ P Z : Set Sph, SeatA J P Z →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
    ∃ U, DomA J (x.key J .redraw) U ∧ ∀ t, ∀ p ∈ closure U, p ∈ J.e.near (-(5 * J.L)) → p ∉ (x.key J .redraw).2.trace →
      p ∈ shoreOf J (x.key J .redraw) t → p ∈ flk J (dep x) t.opp → p = J.e.turn (pt 0)

/-- B5 (as A3 and R3). The chart. -/
def ChartStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z : Set Sph, SeatA J P Z → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
  ∀ (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
    ∀ U, DomA J (x.key J .redraw) U → ∃ (a : ChordData) (b ℓ m : Side → ℝ), ChartA J Z r (x.key J .redraw) U a b ℓ m

/-- B6 (as A4 and R4). The charts can be chosen measurably. -/
def MeasStepG : Prop := ∀ J : Junction, Fit J → ∀ (Z : Set Sph) (r : Side → ℝ), ∃ alt : Key → ChordData, Measurable alt ∧
  ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → DomA J k U → ChartA J Z r k U a b ℓ m →
    ∃ b' ℓ' m' : Side → ℝ, ChartA J Z r k U (alt k) b' ℓ' m'

/-- B7 (as A5 and R5). The two gates, with constants which do not depend on the key. -/
def GateStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z : Set Sph, SeatA J P Z → ∀ r : Side → ℝ, ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
  ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ m : Side → ℝ), SlitA J k → ApartA J k → DomA J k U → ChartA J Z r k U a b ℓ m →
    ∃ (core : SphereMap) (gate : Fin 2 → Gate),
      (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧ PlacedA J Z ℓ m ⟨a, core, gate⟩ ∧
      ∀ i, |level (a.f (gate i rCenter))| ≤ H

/-- B8 (as A7). The later parts of the path and of the flanks do not reach the core. -/
def CutStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z : Set Sph, SeatA J P Z →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomA J (x.key J .redraw) U → ChartA J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedA J Z ℓ m Q →
      ∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw))

/-- B9. Near the core the region of the chord and the alternative domain agree. -/
def SideStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z : Set Sph, SeatA J P Z →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomA J (x.key J .redraw) U → ChartA J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedA J Z ℓ m Q →
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .redraw x \ gcut J (x.key J .redraw))) →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      ∀ q ∈ fitDom Q, ∀ p ∈ closure half, (x.zoomed J .redraw).f p = Q.d.f q →
        ∀ᶠ z in 𝓝[half] p, (x.zoomed J .redraw).f z ∈ U

/-- B10 (as A8). Near an arc of the outer tube which follows the chord, the region of the chord is covered by the core. -/
def CoverStepG : Prop := ∀ J : Junction, Fit J → Arcs J → ∀ P Z : Set Sph, SeatA J P Z →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), ChdA J x r N₀ B₀ → FlanksA J P Z x → SlitA J (x.key J .redraw) → RestA J x →
  ∀ (U : Set Sph) (Q : Partition 2) (b ℓ m : Side → ℝ), DomA J (x.key J .redraw) U → ChartA J Z r (x.key J .redraw) U Q.d b ℓ m →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → PlacedA J Z ℓ m Q → SlitRegions (x.zoomed J .redraw) Q →
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.arrivalArc (c.map (x.zoomed J .redraw).f) →
          ∀ p ∈ (c.map (x.zoomed J .redraw).f).trace, ∀ᶠ z in 𝓝 p,
            z ∈ (x.zoomed J .redraw).region → z ∈ Q.d.f '' Q.common

end Lib.N11_4Arw
end IGBlueprint
