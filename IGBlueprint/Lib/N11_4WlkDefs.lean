import IGBlueprint.Lib.N11_4RdgDefs

/-!
# Node 11.4, the departure of a walk: the cut and the parts

A walk on the side `s` crosses the box of the shield label of `s`, between the wall on the side `s` and the middle,
which is the flank on the other side. `twin J s` is the junction whose middle label is that shield label, with one
shield, on the side `s.opp`, at the same height; `twinChord` is the chord in it. So the walk is a redrawn chord with one
shield, for the junction `twin J s`. This junction does not satisfy `Junction.OK` (its shield need not fit its middle),
so the parts of `RedrawDesign` are stated here with what they really use:

* `Fit J` in place of `J.OK`: the box of the middle, nothing about the shields;
* `Chd J x` in place of `x.OK J .redraw`: the flanks by their ends only; the rest of what the flanks do is in `Flanks`;
* `Way J P γ`: the arc along which the cut is made, off the line, in place of a member of `midK`.

`WalkFlankStep` is about walks; the other parts (`…StepG`) are about every `Fit` junction. All constants are chosen
before the key. `N11_4WlkRoot` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
  IGBlueprint.Lib.N11_4Rdg

/-! ### The junction of a walk -/

/-- No weight on the side `s`, some weight on the other. -/
def twinWall (s : Side) : Profile :=
  ⟨fun t => match s, t with
    | .left, .left => Wall.constant 0
    | .right, .right => Wall.constant 0
    | _, _ => Wall.constant 1, none, 0⟩

/-- The junction of a walk on the side `s`: its middle is the shield label of `s`, its only shield the middle. -/
def twin (J : Junction) (s : Side) : Junction where
  A := ⟨J.A.w, 1, fun h => J.A.edge h s, fun _ _ => J.A.mid J.i, fun _ _ _ _ _ => False⟩
  p := twinWall s
  e := J.e
  L := J.L
  N := J.N
  H := J.H
  δ := J.δ
  σ := J.σ
  mid := fun h => J.edge h s
  edge := fun _ _ => J.mid J.i
  midK := fun h => J.edgeK h s
  edgeK := fun _ _ => J.midK J.i
  i := J.h
  h := 0
  j := J.h
  a := 0
  b := 0

/-- The chord of a walk, with its base height moved to the height of the shields. -/
def twinChord (J : Junction) (x : DepChord) : DepChord := ⟨J.deep x.D, x.d, x.c⟩

/-! ### What the parts use -/

/-- What the parts use of the labels. -/
structure Fit (J : Junction) : Prop where
  pos : 0 < J.L
  box : LabelBox (J.A.mid J.i) J.e J.N J.H (J.mid J.i)
  inner : Inner (J.mid J.i)
  band : (J.A.mid J.i).B.area ⊆ band 0 (J.L / 2)
  thr : ∃ n : ℝ, 8 ≤ n ∧ Through (J.A.mid J.i).broad J.e J.L n

theorem Fit.vband {J : Junction} (hJ : Fit J) : (J.A.mid J.i).B.valid ∧ (J.A.mid J.i).B.area ⊆ IGBlueprint.band 0 (J.L / 2) ∧ True :=
  ⟨hJ.box.box ▸ hJ.box.valid.1, hJ.band, trivial⟩

/-- What the parts use of the chord, without its flanks. -/
structure Chd (J : Junction) (x : DepChord) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J .redraw).good
  bounded : (x.zoomed J .redraw).bounded N₀ B₀
  launch : (x.zoomed J .redraw).launch = J.e.turn (pt 0)
  goal : (x.zoomed J .redraw).goal = J.e.turn pole
  chord : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → halfChord (x.c t)
  region : IsComp (half \ ⋃ t, (x.c t).trace) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (departSide J.e s)).trace
  meets : ((x.zoomed J .redraw).region ∩ (J.box .redraw).F.box.area).Nonempty
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J .redraw).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    x.d.w.cum s |u| = r s
  clean : J.Clean (x.zoomed J .redraw)

/-! ### The definitions of `N11_4RdgDefs` with the level `6L`

Seen from the box of a walk the middle lies deeper by up to `L`: before its own box the flank reaches up to the level `5L`, after
the window it never comes back within `6L`. So the hull and the gate of a walk use the level `6L` where those of the redrawn chord
use `5L`. Same names and words otherwise. -/

/-- The cut and all levels beyond `6L` towards the center: what the gate has to keep off. -/
def off6 (J : Junction) (K₁ : Set Sph) : Set Sph := K₁ ∪ (J.e.near (-(6 * J.L)))ᶜ

/-- What the labels say about the two flanks of one chord; `P` is a closed set fixed before the chord. -/
structure FlankFacts (J : Junction) (P : Set Sph) (x : DepChord) : Prop where
  -- a side without shield
  wall : ∀ t, J.e.wallValue (J.p.wall t) = 0 →
    flk J x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay ∧
    bar J (x.key J) t ⊆ closure t.physicalRay ∪ (J.e.near (-(19 * J.L)))ᶜ
  -- a side with a shield
  arc : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → (x.c t).Simple ∧ flk J x t ⊆ closure half ∧
    ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J (x.key J) t ∧
      g 0 = J.e.turn (pt 0) ∧ g 1 ∉ J.e.near (-(19 * J.L)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → g u ∉ Win J → g v ∉ J.e.near (-(6 * J.L))
  sub : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → bar J (x.key J) t ⊆ flk J x t ∧
    flk J x t \ bar J (x.key J) t ⊆ (J.e.near (-(6 * J.L)))ᶜ
  inP : ∀ t, flk J x t ∩ J.e.near (-(14 * J.L)) ⊆ P

/-- The chart of the alternative domain of the key `k`, scaled so that the right mark is `1`. `ε` tells which
physical mark is the right one; `ℓ` are the ends of the first parts of the flanks. -/
structure RedrawChart (J : Junction) (r : Side → ℝ) (r₀ : ℝ) (K₁ : Set Sph) (ε : ℝ) (k : Key) (U : Set Sph)
    (a : ChordData) (b ℓ : Side → ℝ) : Prop extends BoxChart J r r₀ U a b where
  unit : b .right = 1
  side_mark : ∀ s, a.f (realPt (s.sign * b s)) = (J.box .free).F.box.F ⟨r₀, ε * (s.sign * (5 / 4))⟩
  short : ∀ s, 0 < ℓ s ∧ ℓ s < b s
  shore : ∀ s : Side, ∀ y ∈ s.ray, |y| < ℓ s →
    a.f (realPt y) ∈ shoreOf J k (departSide J.e s) ∧
    a.f (realPt y) ∈ Win J ∧ a.f (realPt y) ∉ K₁ ∧ a.f (realPt y) ≠ J.e.turn (pt 0)
  rest : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → a.f u ∈ off6 J K₁
  inj : ∀ u ∈ half ∪ seg ℓ, ∀ v ∈ closure half, a.f v = a.f u → v = u

/-- Where the gate lies: the core holds all connected sets over `S` which start at the end, and keeps off all
connected sets over `off6` which reach the line beyond `ℓ`. -/
structure Placed (J : Junction) (K₁ S : Set Sph) (ℓ : Side → ℝ) (Q : Partition 1) : Prop where
  fit : fitDom Q ⊆ half ∪ seg ℓ
  pole_off : pole ∉ closure Q.common
  cap : Q.inCap 0 pole
  holds : ∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → Q.d.f '' Y ⊆ S →
    Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded
  keeps : ∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ u ∈ W, u ∉ half ∧ u ∉ seg ℓ) →
    Q.d.f '' W ⊆ off6 J K₁ → Disjoint W (fitDom Q)

/-- The arc along which the fixed cut is made: from the box to the far side, in the open half plane, off `P` and off the
tube of the fronts. -/
structure Way (J : Junction) (P : Set Sph) (γ : Curve) : Prop where
  start : γ.start ∈ (J.A.mid J.i).B.v
  half : γ.trace ⊆ half
  tube : OffTube J.e 0 (J.A.mid J.i).broad 1 γ
  stage : Disjoint γ.trace (closure (J.e.near (5 * J.L)))
  straight : Straight (J.A.mid J.i).B γ
  far : γ.finish ∉ J.e.near (-(12 * J.L))
  off : Disjoint P γ.trace

/-- Some front joins the box to the end. -/
def Fed (J : Junction) : Prop := ∃ d : Curve, (J.A.mid J.i).broad.follows d ∧ d.start ∈ (J.A.mid J.i).B.v ∧
  d.trace ⊆ closure half ∧ J.e.turn (pt 0) ∈ d.trace

/-- `P` holds the flanks up to the level `14L`; `Z` holds their central parts there, and is off the tube of the fronts. -/
structure Seat (J : Junction) (P Z : Set Sph) : Prop where
  closed : IsClosed P
  low : halfᶜ ⊆ P
  area : Disjoint P (J.box .free).F.box.area
  central : IsClosed Z
  c_area : Disjoint Z (J.box .free).F.box.area
  c_near : Disjoint Z (closure (J.e.near (6 * J.L)))
  c_tube : ∀ k, k + 1 < (J.A.mid J.i).broad.n → Disjoint Z (closure ((J.A.mid J.i).broad.patch k))

/-- What the labels say about the flanks of one chord. `split`: a flank with a shield, as a path from the end; up to the
time `s` it is outside its own box, after `s` it is the central part; the key is its part up to the time `τ`. -/
structure Flanks (J : Junction) (P Z : Set Sph) (x : DepChord) : Prop where
  facts : FlankFacts J P x
  split : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ (g : ℝ → Sph) (s τ : ℝ), 0 ≤ s ∧ s ≤ τ ∧ τ ≤ 1 ∧
    ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = flk J x t ∧ g '' Icc 0 τ = bar J (x.key J) t ∧
    g 0 = J.e.turn (pt 0) ∧ g 1 = J.e.turn pole ∧ (∀ u ∈ Icc 0 s, g u ∈ J.e.near (-(5 * J.L))) ∧
    ∀ u ∈ Icc s 1, g u ∈ Z ∨ g u ∉ J.e.near (-(14 * J.L))

/-! ### The parts -/

/-- W1. The flanks of a walk, and the arc for the cut. -/
def WalkFlankStep : Prop := ∀ J : Junction, J.OK → ∀ s, J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) →
  Fed (twin J s) ∧ ∃ (P Z : Set Sph) (γ : Curve), Seat (twin J s) P Z ∧ Way (twin J s) P γ ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J (.walk s) r N₀ B₀ →
      Flanks (twin J s) P Z (twinChord J x)

/-- W2 (as R2). The fixed cut and hull, and the domain of each key. -/
def BaseStepG : Prop := ∀ J : Junction, Fit J → Fed J → ∀ (P Z : Set Sph) (γ : Curve), Seat J P Z → Way J P γ →
  ∃ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S ∧ S ⊆ J.e.near (-(6 * J.L)) ∧ P ∩ K₁ ⊆ (Win J)ᶜ ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), Chd J x r N₀ B₀ → Flanks J P Z x →
      KeyFits J K₁ x ∧ ∃ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U

/-- W3 (as R3). The chart of the domain of a key. -/
def ChartStepG : Prop := ∀ J : Junction, Fit J → ∀ (P Z : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph), Seat J P Z →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(6 * J.L)) → P ∩ K₁ ⊆ (Win J)ᶜ → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), Chd J x r N₀ B₀ → Flanks J P Z x → KeyFits J K₁ x →
        ∀ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
          ∃ (a : ChordData) (b ℓ : Side → ℝ), RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ

/-- W4 (as R4). The charts can be chosen measurably. -/
def MeasStepG : Prop := ∀ J : Junction, Fit J → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ (r : Side → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ alt : Key → ChordData, Measurable alt ∧
    ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S k U →
      RedrawChart J r r₀ K₁ ε k U a b ℓ → ∃ b' ℓ' : Side → ℝ, RedrawChart J r r₀ K₁ ε k U (alt k) b' ℓ'

/-- W5 (as R5). The gate, with constants which do not depend on the key. -/
def GateStepG : Prop := ∀ J : Junction, Fit J → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  S ⊆ J.e.near (-(6 * J.L)) → ∀ (r : Side → ℝ) (ε : ℝ), ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
    ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S k U →
      RedrawChart J r r₀ K₁ ε k U a b ℓ → ∃ (core : SphereMap) (gate : Fin 1 → Gate),
        (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧
        Placed J K₁ S ℓ ⟨a, core, gate⟩ ∧ |level (a.f (gate 0 rCenter))| ≤ H

/-- W6 (as R6). The marks, uniformly. -/
def MarkStepG : Prop := ∀ J : Junction, Fit J → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → b .right = 1 →
      (∀ s, b s ∈ Icc δ δ⁻¹) ∧ ∀ c, halfChord c → c.Simple → c.map a.f ∈ (J.box .free).F.startEvent →
        (J.box .free).F.small.follows ((J.box .free).F.box.fromW (c.map a.f)) →
        ∀ s : Side, Disjoint c.trace (sBall (realPt (s.sign * b s)) δ)

/-- W7 (as R7). The comparison of the reversed chord with the fixed one, uniformly. -/
def ReverseStepG : Prop := ∀ J : Junction, Fit J → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ (N : ℕ) (B δ H : ℝ), 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → ∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
      E.before.d = a.reverse ∧ E.alt.d = (J.box .free).F.fixed ∧ E.shieldsAll (J.box .free).F.rear

/-- W8 (as R8). Room after a front, uniformly. -/
def FrontRoomStepG : Prop := ∀ J : Junction, Fit J → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → ∀ c, (J.box .free).F.front c → a.launch = c.start →
      (J.box .free).F.small.beyond a (fun _ => 0) δ c

/-- W9 (as R9). The chart of the chord itself against the alternative one. -/
def UseStepG : Prop := ∀ J : Junction, Fit J → ∀ (P Z : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph), Seat J P Z →
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(6 * J.L)) →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), Chd J x r N₀ B₀ → Flanks J P Z x → KeyFits J K₁ x →
  ∀ (ε : ℝ) (U : Set Sph) (Q : Partition 1) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
    RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ → (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J K₁ S ℓ Q →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (depCut J .redraw x \ rcut J K₁ (x.key J))) ∧
      (∃ T : Set Sph, IsPreconnected T ∧ T ⊆ closure half ∧ pole ∈ T ∧
        (∃ u ∈ T, (x.zoomed J .redraw).f u = Q.d.f (Q.gate 0 (1 + rCenter))) ∧
        Disjoint ((x.zoomed J .redraw).f '' T) (Q.d.f '' (Q.gate 0 '' transverse))) ∧
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
          (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
            c'.map Q.d.f = c.map (x.zoomed J .redraw).f ∧
            (x.zoomed J .redraw).f '' c.trace ⊆ Q.d.f '' c'.trace) ∧
          ∀ u ∈ c.trace, ∀ v ∈ closure half,
            (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u

end Lib.N11_4Wlk
end IGBlueprint
