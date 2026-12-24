import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.S2_N11_4Models

/-!
# Node 11.4: the stroke states of a walk, and the three stroke comparisons, stated once

Used by the walk half (`N11_4WalkRoot`) and by the redraw half of lem:stripfactor (IG.tex 5750–5974).

**Nothing in the three statements is proved.** `DepartureLocalStmt`, `ArrivalLocalStmt` and
`MiddleStmt` are to be read by a second reader before anybody proves them. The only theorems here are
about the walk states and that the statements with locality give those without.

The geometry which a statement may use is exactly what `Models`, `Central` and `ArcLabel.valid` give
at one declared triple (`Junction.OK`), and a description of the chord near the end: it is a chart of
a component of the half plane minus two flanks (and minus the path drawn so far), with the reading
`r` on the flanks in the window of the end. A flank without label runs along the wall in that window:
in a walk that is the wall at the first stroke, and the first walk at the second stroke, at an end
where the second stroke is active.

* departure: `Comparison 1`, gate beyond `w`, rails on the flanks (11.3, departures);
* arrival: `Comparison 2`, chord from a point of `v` to the end (11.3, arrivals);
* middle: a `Comparison n` between the tip on the first box and the first `v` of the other (11.1).

`clearW` is part of `Comparison.validW`: a rail point may not be the image of a listed mark, of
whatever weight. So each `OK` asks that no mark but the launch point sits in the window of the end
(`Junction.Clean`; in the middle also the base of the path, which is the end point of the first
end). Where the marks of the strokes of a walk sit: at the launch point or base; at the images
of the jumps of the wall (`passWord_mem_marks_iff`, excluded by `p.clearEnds (D - 40L)`); after a
connector only at jumps of the reading (`mem_marks_atNewRoot_iff_jump`); and a strand carries the
listed points along with their weights (`Stage.reword`). None of this is proved for a walk here.

Locality at a departure and at an arrival: the alternative chord and the gates are functions of `Key`
and nothing else: the flanks from the end up to the level `20L` past the box at the shield height, and
the path near its tip up to the level `20L` past the box which it meets. In the middle the corridor
between the two ends is common to both chords, so the alternative chord sees the whole flanks (never
the path before the crossing), and the gates see the heights and the two keys.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4

open IGBlueprint

/-! ### The stroke states of one side -/

/-- The chord of a walk at a cursor, read in the strip by the chart `φ` of the pass. -/
def strokeData (φ : SphereMap) (c : Cursor) : ChordData := ⟨c.w, φ ∘ c.chart⟩

/-- What the pass has drawn at a cursor, in the strip. -/
def strokePath (φ : SphereMap) (c : Cursor) : Curve := c.past.map φ

/-- The first pass of the side `s` beside the middle `M`, with the field `h`. -/
def sidePass (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) : Pass :=
  upPass k s (u.inSide (incident M s.sign)) h

/-- The chart of the second pass of the side `s`. -/
def downFrame (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) : SphereMap :=
  (incident M s.sign).chart ∘ (sidePass k s u M h).retained.chart ∘ exchange

/-- The state of the first walk after `n` stages: chord and path, in the strip. -/
def upState (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) (n : ℕ) : ChordData × Curve :=
  let c := (sidePass k s u M h).cursor n
  (strokeData (incident M s.sign).chart c, strokePath (incident M s.sign).chart c)

/-- The state of the second walk after `n` stages. -/
def downState (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) (n : ℕ) : ChordData × Curve :=
  let c := (sidePass k s u M h).down.cursor n
  (strokeData (downFrame k s u M h) c, strokePath (downFrame k s u M h) c)

/-- Before the first stage the chord is the chart of the pocket with the word of the pass. -/
theorem upState_zero (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) :
    (upState k s u M h 0).1 =
      ⟨passWord k s (u.inSide (incident M s.sign)), (incident M s.sign).chart⟩ := rfl

/-- The last state of the first walk is the walk which `bufferedWalks` records. -/
theorem upState_length (k : ℝ) (s : Side) (u : Wall) (M : Curve) (h : HField) :
    (upState k s u M h (sidePass k s u M h).length).2 =
      (bothPasses k s (u.inSide (incident M s.sign)) h).1.map (incident M s.sign).chart := rfl

/-! ### One declared triple at one end, with its models -/

/-- A label with its box, its compact set of central arcs, and its offset towards the end. -/
structure Piece where
  X : ArcLabel
  F : BoxData
  K : Set Curve
  off : ℝ

/-- A triple `(i, h, j)` with offsets `a`, `b` at the end `e`, and the data of `Modelled`. -/
structure Junction where
  A : Labels
  p : Profile
  e : End
  L : ℝ
  N : ℕ
  H : ℝ
  δ : ℝ
  σ : ℝ
  mid : Fin A.m → BoxData
  edge : Fin A.w → Side → BoxData
  midK : Fin A.m → Set Curve
  edgeK : Fin A.w → Side → Set Curve
  i : Fin A.m
  h : Fin A.w
  j : Fin A.m
  a : ℕ
  b : ℕ

/-- Which box the stroke crosses, and what bounds it. `redraw`: the middle box between the two
shields. `walk s`: the box of the shield label of the side `s`, between the wall (or the other walk)
on `s` and the middle. `free`: the middle box between the two walls (the walk-free chord). -/
inductive Shape | redraw | walk (s : Side) | free

namespace Junction

variable (J : Junction)

structure OK : Prop where
  pos : 0 < J.L
  valid : J.A.valid J.p J.e J.L
  models : Models J.A J.p J.e J.L J.N J.H J.δ J.mid J.edge
  central : Central J.A J.p J.e J.L J.σ J.midK J.edgeK
  small : J.a ≤ 1 ∧ J.b ≤ 1 ∧ min J.a J.b = 0
  fits : J.A.fits J.i J.h J.j J.a J.b

/-- The first middle of the triple; for the second, exchange `i, a` with `j, b` (`Labels.valid`). -/
def midPiece : Piece := ⟨J.A.mid J.i, J.mid J.i, J.midK J.i, J.a * J.L⟩

def edgePiece (s : Side) : Piece :=
  ⟨J.A.edge J.h s, J.edge J.h s, J.edgeK J.h s, ((max J.a J.b : ℕ) : ℝ) * J.L⟩

def box : Shape → Piece
  | .walk s => J.edgePiece s
  | _ => J.midPiece

/-- The label of the flank on the physical side `t`; `none` for a flank which runs along the wall in
the window. -/
def flank : Shape → Side → Option Piece
  | .redraw, t => if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none
  | .walk s, t => if t = s then none else some J.midPiece
  | .free, _ => none

/-- A walk has a box only on a side which is active at this end. -/
def allows : Shape → Prop
  | .walk s => J.e.wallValue (J.p.wall s) ≠ 0
  | _ => True

/-- The height of the shields over the base height `D`. -/
def deep (D : ℝ) : ℝ := D + ((max J.a J.b : ℕ) : ℝ) * J.L

/-- A flank, seen from the base height `D`, beside a box at the height `h`. -/
def flankOK (o : Option Piece) (t : Side) (D h : ℝ) (c : Curve) : Prop :=
  match o with
  | none => c.trace ∩ J.e.near (h - 20 * J.L) ⊆ closure t.physicalRay
  | some P => Uses P.X J.e (zoomEnd J.e (D + P.off) c) ∧
      startIn P.K J.e (20 * J.L) (15 * J.L) (centralPart P.X J.e (zoomEnd J.e (D + P.off) c))

/-- A flank from the end up to its first hit of the level `20L`, in the coordinates of a box at the
height `h`. -/
def nearArc (h : ℝ) (c : Curve) : Curve :=
  (J.e.outward (zoomEnd J.e h c)).through (extendedLevel J.e (-(20 * J.L)))

/-- No listed mark, of whatever weight, sits in the window of the end, except at the launch point.
The chord is in the coordinates of a box. -/
def Clean (d : ChordData) : Prop :=
  ∀ u ∈ d.w.marks, u ≠ 0 → d.f (realPt u) ∉ J.e.near (-(20 * J.L))

/-- The same for the path drawn so far, read backwards from the tip on the box. -/
def nearSlit (h : ℝ) (P : Curve) : Curve :=
  (zoomEnd J.e h P.rev).through (extendedLevel J.e (-(20 * J.L)))

end Junction

/-- The chord in the coordinates of a box at the height `h`. -/
def zoomData (e : End) (h : ℝ) (d : ChordData) : ChordData :=
  ⟨d.w, dilation (Real.exp (-(e.sign * h))) ∘ d.f⟩

/-- The physical side on which the side `s` of a chord lies which leaves the end `e`. -/
def departSide (e : End) (s : Side) : Side := if e = .bottom then s else s.opp

/-- The same for a chord which arrives at the end `e`. -/
def arriveSide (e : End) (s : Side) : Side := if e = .top then s else s.opp

/-- What the alternative chord and the gates may depend on: the two flanks near the end, and the path
drawn so far near its tip (not used at a departure). -/
abbrev Key := (Side → Curve) × Curve

/-! ### Departure -/

/-- A chord which leaves the end, with its two flanks (in the strip). -/
structure DepChord where
  D : ℝ
  d : ChordData
  c : Side → Curve

namespace DepChord

variable (J : Junction) (κ : Shape) (x : DepChord)

def height : ℝ := x.D + (J.box κ).off

def zoomed : ChordData := zoomData J.e (x.height J κ) x.d

def key : Key := (fun s => J.nearArc (J.deep x.D) (x.c s), default)

/-- `r` is indexed by the sides of the chord. -/
structure OK (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J κ).good
  bounded : (x.zoomed J κ).bounded N₀ B₀
  launch : (x.zoomed J κ).launch = J.e.turn (pt 0)
  goal : (x.zoomed J κ).goal = J.e.turn pole
  flanks : ∀ t, J.flankOK (J.flank κ t) t x.D (x.height J κ) (x.c t)
  region : IsComp (half \ ⋃ t, (x.c t).trace) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (departSide J.e s)).trace
  meets : ((x.zoomed J κ).region ∩ (J.box κ).F.box.area).Nonempty
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J κ).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    x.d.w.cum s |u| = r s
  clean : J.Clean (x.zoomed J κ)

end DepChord

/-- The box of a middle label with its longer tube as outer tube: what `narrowBox` of the protected
stroke does.  An edge label has no longer tube. -/
def longerBox (P : Piece) : BoxData := { P.F with outer := P.X.longer }

/-- The departure comparison, without locality.  A label which no chord uses is not asked about.
The last clause is for the protected stroke: the alternative chord leaves room in the longer tube. -/
def DepartureStmt : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : DepChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          A.alt.d.launch = (J.box κ).F.point ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            ∀ c ∈ (J.box κ).F.K, (longerBox (J.box κ)).openRoute A r δ c)

/-- The departure comparison with the alternative chord and the gates read from the key. -/
def DepartureLocalStmt : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 1 → ℂ → Sph), Measurable alt ∧
        ∀ x : DepChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 1, departureW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J) ∧
            A.alt.d.launch = (J.box κ).F.point ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              ∀ c ∈ (J.box κ).F.K, (longerBox (J.box κ)).openRoute A r δ c) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails

theorem departure_of_local (h : DepartureLocalStmt) : DepartureStmt := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, h4, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3, h4⟩

/-! ### Arrival -/

/-- A chord which goes from a point of `v` to the end, with the flanks and the path `P` drawn so far
(all in the strip). -/
structure ArrChord where
  D : ℝ
  d : ChordData
  c : Side → Curve
  P : Curve

namespace ArrChord

variable (J : Junction) (κ : Shape) (x : ArrChord)

def height : ℝ := x.D + (J.box κ).off

def zoomed : ChordData := zoomData J.e (x.height J κ) x.d

/-- The path drawn so far, from the tip backwards, in the coordinates of the box. -/
def back : Curve := zoomEnd J.e (x.height J κ) x.P.rev

def key : Key := (fun s => J.nearArc (J.deep x.D) (x.c s), J.nearSlit (x.height J κ) x.P)

structure OK (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  good : (x.zoomed J κ).good
  bounded : (x.zoomed J κ).bounded N₀ B₀
  tip : x.d.launch = x.P.finish
  launch : (x.zoomed J κ).launch ∈ (J.box κ).F.box.v
  goal : (x.zoomed J κ).goal = J.e.turn (pt 0)
  central : startIn (J.box κ).K J.e (20 * J.L) (15 * J.L) (x.back J κ)
  crossing : (x.back J κ).through (J.box κ).F.box.w ∈ (J.box κ).F.K
  first : (x.back J κ).trace ∩ (J.box κ).F.box.v ⊆ {(x.back J κ).start}
  flanks : ∀ t, J.flankOK (J.flank κ t) t x.D (x.height J κ) (x.c t)
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (arriveSide J.e s)).trace ∪ x.P.trace
  meets : ((x.zoomed J κ).region ∩ (J.box κ).F.box.area).Nonempty
  -- on the flanks the reading of the end, on the two banks of the path nothing; nothing is asked
  -- at the points common to both
  readings : ∀ s, ∀ u ∈ s.ray, (x.zoomed J κ).f (realPt u) ∈ J.e.near (-(20 * J.L)) →
    (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r s) ∧
    (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  clean : J.Clean (x.zoomed J κ)
  -- the path so far is an arc from a point of a ray which has not reached a flank at its tip, and the
  -- far end of the region is not on it
  path_simple : x.P.Simple
  path_base : x.P.start ∉ half
  tip_off : ∀ t, x.P.finish ∉ (x.c t).trace
  far_off : x.d.f pole ∉ x.P.trace
  -- after its first `w` the path, read from the tip backwards, stays off the middle of the box
  center : Disjoint ((J.box κ).F.box.fromW (x.back J κ)).trace
    ((J.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

end ArrChord

def ArrivalStmt : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
        ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧ A.before.d = x.zoomed J κ ∧
          (κ = .free →
            (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
            (J.box κ).X.longer.room A.alt.d r δ)

def ArrivalLocalStmt : Prop :=
  ∀ (J : Junction), J.OK → ∀ κ, J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      N11_4R.boxValid (J.box κ).F N H ∧
      ∃ (alt : Key → ChordData) (place : Key → Fin 2 → ℂ → Sph), Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ →
          ∃ A : Comparison 2, arrivalW (J.box κ).F A r N B δ H ∧
            A.before.d = x.zoomed J κ ∧ A.alt.d = alt (x.key J κ) ∧
            (κ = .free →
              (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
              (J.box κ).X.longer.room A.alt.d r δ) ∧
            ∀ i, EqOn (A.before.place i) (place (x.key J κ) i) withRails

theorem arrival_of_local (h : ArrivalLocalStmt) : ArrivalStmt := by
  intro J hJ κ hκ hU r hr N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, hH, hv, alt, place, -, hx⟩ := h J hJ κ hκ hU r hr N₀ B₀
  refine ⟨N, B, δ, H, hB, hδ, hH, hv, fun x ok => ?_⟩
  obtain ⟨A, h1, h2, -, h3, -⟩ := hx x ok
  exact ⟨A, h1, h2, h3⟩

/-! ### Middle -/

/-- A chord from a tip on `w` of the box at the first end towards the other end. -/
structure MidChord where
  D₀ : ℝ
  D₁ : ℝ
  d : ChordData
  c : Side → Curve
  P : Curve

namespace MidChord

variable (J₀ J₁ : Junction) (κ : Shape) (x : MidChord)

def height₀ : ℝ := x.D₀ + (J₀.box κ).off

def height₁ : ℝ := x.D₁ + (J₁.box κ).off

/-- The path so far in the coordinates of the first box. -/
def past : Curve := zoomEnd J₀.e (x.height₀ J₀ κ) x.P

/-- The crossing of the first box, from `v` to `w`. -/
def cross : Curve := (J₀.box κ).F.box.crossing (x.past J₀ κ)

/-- What the gates may depend on: the two heights, and the keys of the two ends. -/
def key : (ℝ × ℝ) × Key × Key :=
  ((x.D₀, x.D₁), (fun s => J₀.nearArc (J₀.deep x.D₀) (x.c s), x.cross J₀ κ),
    (fun s => J₁.nearArc (J₁.deep x.D₁) (x.c s), default))

/-- What the alternative chord may depend on: the two heights, the whole flanks and the crossing of
the first box.  The path before the crossing does not enter. -/
def record : (ℝ × ℝ) × Key := ((x.D₀, x.D₁), x.c, x.cross J₀ κ)

/-- The two junctions are the two ends of one copy (the labels of the two ends are different sets). -/
structure Ends (J₀ J₁ : Junction) : Prop where
  ok₀ : J₀.OK
  ok₁ : J₁.OK
  profile : J₀.p = J₁.p
  scale : J₀.L = J₁.L
  other : J₀.e ≠ J₁.e

/-- `ρ s z` is the reading at the point `z` of the boundary of the strip, or of a flank, seen from the
side `s` of the chord: the walls and the other strokes are the same for every `x`. -/
structure OK (r₀ r₁ : Side → ℝ) (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  apart : 40 * J₀.L ≤ x.height₀ J₀ κ + x.height₁ J₁ κ
  good : x.d.good
  bounded : x.d.bounded N₀ B₀
  -- the path so far is an arc, as that of an arriving chord (`ArrChord.OK`)
  path_simple : x.P.Simple
  -- and it stays in the closed half plane
  path_half : x.P.trace ⊆ closure half
  tip : x.d.launch = x.P.finish
  goal : x.d.goal = J₁.e.turn (pt 0)
  front : (J₀.box κ).F.front (x.past J₀ κ)
  flanks₀ : ∀ t, J₀.flankOK (J₀.flank κ t) t x.D₀ (x.height₀ J₀ κ) (x.c t)
  flanks₁ : ∀ t, J₁.flankOK (J₁.flank κ t) t x.D₁ (x.height₁ J₁ κ) (x.c t)
  region : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region
  banks : ∀ s, bank x.d.f s ⊆ (x.c (departSide J₀.e s)).trace ∪ x.P.trace
  meets₀ : ((zoomData J₀.e (x.height₀ J₀ κ) x.d).region ∩ (J₀.box κ).F.box.area).Nonempty
  meets₁ : ((zoomData J₁.e (x.height₁ J₁ κ) x.d).region ∩ (J₁.box κ).F.box.area).Nonempty
  readings₀ : ∀ s, ∀ u ∈ s.ray,
    (zoomData J₀.e (x.height₀ J₀ κ) x.d).f (realPt u) ∈ J₀.e.near (-(20 * J₀.L)) →
      (x.d.f (realPt u) ∉ x.P.trace → x.d.w.cum s |u| = r₀ s) ∧
      (x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0)
  readings₁ : ∀ s, ∀ u ∈ s.ray,
    (zoomData J₁.e (x.height₁ J₁ κ) x.d).f (realPt u) ∈ J₁.e.near (-(20 * J₁.L)) →
      x.d.w.cum s |u| = r₁ s
  -- along the whole corridor
  off_path : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ x.P.trace →
    x.d.w.cum s |u| = ρ s (x.d.f (realPt u))
  off_flanks : ∀ s, ∀ u ∈ s.ray, x.d.f (realPt u) ∉ ⋃ t, (x.c t).trace → x.d.w.cum s |u| = 0
  -- as `Clean`, but the path has left the end: the two marks of its base are there, at the end point,
  -- and the path may have touched a ray, where the mark of that side then sits
  clean₀ : ∀ u ∈ x.d.w.marks, u ≠ 0 →
    (zoomData J₀.e (x.height₀ J₀ κ) x.d).f (realPt u) ∈ J₀.e.near (-(20 * J₀.L)) →
      (zoomData J₀.e (x.height₀ J₀ κ) x.d).f (realPt u) = J₀.e.turn (pt 0) ∨
        (x.d.f (realPt u) ∈ x.P.trace ∧ x.d.f (realPt u) ∉ half)
  clean₁ : J₁.Clean (zoomData J₁.e (x.height₁ J₁ κ) x.d)

/-- The arcs which the middle stroke records: from the tip to the first `v` of the other box, with
both central parts begun in the compact sets. -/
structure Arc (m : Curve) : Prop where
  simple : m.Simple
  start : m.start = x.d.launch
  inside : m.openTrace ⊆ x.d.region
  finish : (zoomEnd J₁.e (x.height₁ J₁ κ) m).finish ∈ (J₁.box κ).F.box.v
  first : (zoomEnd J₁.e (x.height₁ J₁ κ) m).trace ∩ (J₁.box κ).F.box.v ⊆
    {(zoomEnd J₁.e (x.height₁ J₁ κ) m).finish}
  central₀ : startIn (J₀.box κ).K J₀.e (20 * J₀.L) (15 * J₀.L)
    ((x.cross J₀ κ).join (zoomEnd J₀.e (x.height₀ J₀ κ) m))
  central₁ : startIn (J₁.box κ).K J₁.e (20 * J₁.L) (15 * J₁.L)
    (zoomEnd J₁.e (x.height₁ J₁ κ) m).rev
  crossing₁ : (zoomEnd J₁.e (x.height₁ J₁ κ) m).rev.through (J₁.box κ).F.box.w ∈ (J₁.box κ).F.K
  -- the arc starts on `w` of the first box and does not come back to its middle
  center₀ : Disjoint (zoomEnd J₀.e (x.height₀ J₀ κ) m).trace
    (interior ((J₀.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
  center₁ : Disjoint ((J₁.box κ).F.box.fromW (zoomEnd J₁.e (x.height₁ J₁ κ) m).rev).trace
    ((J₁.box κ).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2})

end MidChord

/-- The middle comparison, with three gates: one on each flank of the path at the first end, and one
from flank to flank beyond the first `v` of the other box.  Every arc of the stroke is recorded,
identically, under both chords; the alternative chord is a function of `record`, the gates are a
function of `key`, and near a region the alternative chord depends only on `key` and on the chord
there.

The alternative partition, the stop and the test are meant to be chosen from `record`: the law of the
alternative chord, which is the reference law of the stroke, is for each `k` a finite kernel in
`record`, and the slit chord is tested (`Kp`), read (`rd`) and drawn again (`phys`) by maps which are
jointly measurable in the record and the curve.  What is read of a whole chord is an initial part
of it, and a chord which begins with a recorded arc is read as that arc.  For almost every chord
what is read of a tested chord is an arc.  This is asked almost surely only: `Arc.inside` speaks of
the region of `x.d`, hence of the path, which is not in `record`; a chord does not touch the banks
of the path, where the weight is zero. -/
def MiddleStmt : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → ∀ κ, J₀.allows κ → J₁.allows κ →
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (C : MidChord → Comparison 3) (alt : (ℝ × ℝ) × Key → ChordData)
          (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph), Measurable alt ∧
          (∀ k, ordinary k → ∃ (R : Kernel ((ℝ × ℝ) × Key) Curve)
              (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
            IsFiniteKernel R ∧ Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
            ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
              let z := x.record J₀ κ
              (C x).law k true = R z ∧
              (C x).law k false =
                ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
              (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
              (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
              (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
              ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            Comparison.validW (C x) N B δ ∧ (C x).before.d = x.d ∧
            (C x).alt.d = alt (x.record J₀ κ) ∧
            (∀ i, EqOn ((C x).before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            ∀ m, x.Arc J₀ J₁ κ m → ∀ t,
              let P := (C x).A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined (C x).S c ∧ P.read (C x).S c ∈ (C x).keep ∧
                P.physical (P.read (C x).S c) = m) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
              (C x).alt.d.agrees (C y).alt.d Z

/-! ### One thing 11.3 does not give

The redraw half needs the exterior measure as a kernel in the record. `departuresW` chooses a map `E`
which is measurable in the crossing for each alternative chord, not jointly. -/

/-- Joint measurability of `E` along a measurable family of alternative chords. -/
def ExteriorJoint (F : BoxData) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ)
    (E : ChordData → Curve → Measure OutsideAux) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (alt : Y → ChordData), Measurable alt →
    (∀ y, ∃ A : Comparison 1, departureW F A r N B δ H ∧ A.alt.d = alt y) →
    Measurable fun z : Y × Curve => E (alt z.1) z.2

end IGBlueprint.Lib.N11_4
