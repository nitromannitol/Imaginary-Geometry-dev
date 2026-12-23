import IGBlueprint.Lib.S2_N11_4ArrivalDesign

/-!
# Node 11.4, the arrival: the repaired design and its cut into parts at the shape `free`

`ArrivalDesign` asks that no point of the line in the fit domain lies over the path drawn so far. But the chord starts
at the tip of the path, so the points of the line next to `0` lie over its two banks (`N11_4ArvOld`). `DesignAt` is the text
of the other group's later state (team/w3), shape by shape: over the path the reading is nothing.

The parts at `free`. Coordinates: those of the box; the end is `e.turn (pt 0)`, and `e.near (-d)` are the levels up to
`d` towards the center. The key is the path from its tip back to its first visit of the level `20L`, the SLIT. The
alternative domain is the half plane up to the level `20L`, less the slit; its chord goes from the tip to the end and has
one mark on each side, over the corner where the level `20L` meets the line. After its first visit of `20L` the path may
come back as far as `6L`, but every arc of the outer tube stays within `4L`. So the two gates lie between `4L` and `5L`.

The parts are the propositions `SlitStep`, `TopStep`, `ChartStepA`, `MeasStepA`, `GateStepA`, `RoomStepA`, `CutStepA`,
`CoverStepA`. Every constant is chosen before the key. `N11_4ArvRoot` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Arv

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-! ### The repaired design -/

/-- The clauses of the design about one chord. -/
structure DesignFor (J : Junction) (κ : Shape) (r : Side → ℝ) (N : ℕ) (B δ H : ℝ) (Q : Partition 2) (x : ArrChord) : Prop where
  -- the alternative chord and the gates
  valid : Partition.validW Q N B δ
  goal : Q.d.goal = (J.box κ).F.point
  once : ∀ u ∈ closure half, Q.d.f u = (J.box κ).F.point → u = pole
  legal : Q.d.w.legal
  one : Q.d.w.atMostOne
  total : ∀ s, Q.d.w.cum s 0 = 0 ∧ Q.d.w.total s = r s
  room : κ = .free → (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    (J.box κ).X.longer.room Q.d r δ
  level : ∀ i, |level (Q.d.f (Q.gate i rCenter))| ≤ H
  launch : Q.d.launch = (x.zoomed J κ).launch
  -- the images of the alternative chart
  cut : ∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ Q.d.region = Kᶜ ∧ Q.d.f pole ∈ K ∧
    (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J κ).region) ∧
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J κ x \ K)) ∧
    (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (K \ arrCut J κ x))
  -- a point of the line is read either on a flank off the path, or along the line from the tip, where nothing is read
  line : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    Q.d.f (realPt y) ∈ J.e.near (-(20 * J.L)) ∧
    ((Q.d.f (realPt y) ∉ arrPath J κ x ∧ Q.d.f (realPt y) ∉ arrFlank J κ x s.opp ∧
        Q.d.f (realPt y) ≠ (x.zoomed J κ).launch ∧ Q.d.f (realPt y) ≠ (x.zoomed J κ).goal ∧
        Q.d.w.cum s |y| = r s) ∨
      ((∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q) ∧ Q.d.w.cum s |y| = 0))
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common
  -- the shields
  shield : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map Q.d.f) → c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded
  cover : ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
    (J.box κ).F.arrivalArc (c.map (x.zoomed J κ).f) →
      ∀ p ∈ (c.map (x.zoomed J κ).f).trace, ∀ᶠ z in 𝓝 p, z ∈ (x.zoomed J κ).region → z ∈ Q.d.f '' Q.common

/-- **The repaired design of the arrival comparison at the shape `κ`.** -/
def DesignAt (κ : Shape) : Prop :=
  ∀ (J : Junction), J.OK → J.allows κ → (∃ c, Uses (J.box κ).X J.e c) →
    ∀ (r : Side → ℝ), (∀ s, -2 < r s) →
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
      ∃ (alt : Key → ChordData) (core : Key → SphereMap) (gate : Key → Fin 2 → Gate), Measurable alt ∧
        ∀ x : ArrChord, x.OK J κ r N₀ B₀ → DesignFor J κ r N B δ H (altPart alt core gate (x.key J κ)) x

/-! ### The slit and the cut -/

/-- The levels from `20L` on. -/
def far (J : Junction) : Set Sph := (J.e.near (-(20 * J.L)))ᶜ

/-- What is cut out of the sphere for the key `k`. -/
def acut (J : Junction) (k : Key) : Set Sph := halfᶜ ∪ far J ∪ k.2.trace

/-- The point of the line at the level `20L` on the physical side `t`. -/
def corner (J : Junction) (t : Side) : Sph :=
  J.e.turn (realPt ((departSide J.e t).sign * Real.exp (20 * J.L)))

/-- The slit: the first part of a member of the compact family of central arcs, up to the level `20L`. -/
structure SlitKey (J : Junction) (k : Key) : Prop where
  fam : ∃ c ∈ J.midK J.i, k.2 = c.through (extendedLevel J.e (-(20 * J.L)))
  simple : k.2.Simple
  half : k.2.trace ⊆ half
  start : k.2.start ∈ (J.box .free).F.box.v
  finish : k.2.finish ∈ far J
  before : ∀ u ∈ Ico (0 : ℝ) 1, k.2.run u ∈ J.e.near (-(20 * J.L))
  crossing : k.2.through (J.box .free).F.box.w ∈ (J.box .free).F.K
  first : k.2.trace ∩ (J.box .free).F.box.v ⊆ {k.2.start}
  center : Disjoint ((J.box .free).F.box.fromW k.2).trace
    ((J.box .free).F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})

/-- How the slit lies in the picture of a chord. -/
structure SlitChord (J : Junction) (x : ArrChord) : Prop where
  tip : (x.key J .free).2.start = (x.zoomed J .free).launch
  -- the rest of the path; it does not come back within `6L`
  rest : ∃ h : ℝ → Sph, ContinuousOn h (Icc 0 1) ∧ h 0 = (x.key J .free).2.finish ∧
    (x.key J .free).2.trace ∪ h '' Icc 0 1 = arrPath J .free x ∧
    (∀ u ∈ Icc (0 : ℝ) 1, h u ∉ J.e.near (-(6 * J.L))) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ (x.key J .free).2.trace → h u = (x.key J .free).2.finish
  -- in the window the flanks run along the line
  flank : ∀ t, arrShift J .free x '' (x.c t).trace ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay

/-- The topology of the cut. The alternative domain is its whole complement. -/
structure SlitDomain (J : Junction) (k : Key) : Prop where
  open_conn : IsConnected (acut J k)ᶜ
  conn : IsConnected (acut J k)
  loc : SphereRiemann.LocConn (acut J k)
  -- the points of the line below the level `20L`, the two corners and the tip are seen once
  line : ∀ p ∈ closure half, p ∉ half → p ∉ far J → IsPreconnected (acut J k \ {p})
  corner : ∀ t, IsPreconnected (acut J k \ {corner J t})
  tip : IsPreconnected (acut J k \ {k.2.start})
  -- the tip and the end are joined off the slit within the level `4L`
  join : ∃ C ⊆ J.e.near (-(4 * J.L)), IsConnected C ∧ k.2.start ∈ C ∧ J.e.turn (pt 0) ∈ C ∧
    C \ {k.2.start, J.e.turn (pt 0)} ⊆ (acut J k)ᶜ

/-! ### The chart and the gates -/

/-- The chart of the alternative domain, scaled so that the right mark is `1`. `b` are the marks, over the corners; the
part of the line within `ℓ` lies over the slit, the part between `ℓ` and `b` over the far levels. -/
structure SlitChart (J : Junction) (r : Side → ℝ) (k : Key) (a : ChordData) (b ℓ : Side → ℝ) : Prop where
  good : a.good
  region : a.region = (acut J k)ᶜ
  launch : a.launch = k.2.start
  goal : a.goal = (J.box .free).F.point
  word : ∀ s, a.w.atSide s = [(s.sign * b s, r s)]
  unit : b .right = 1
  short : ∀ s, 0 < ℓ s ∧ ℓ s < b s
  mark : ∀ s, a.f (realPt (s.sign * b s)) = corner J (arriveSide J.e s)
  -- the line
  outer : ∀ s : Side, ∀ y > b s, a.f (realPt (s.sign * y)) ∈ (arriveSide J.e s).physicalRay ∧
    a.f (realPt (s.sign * y)) ∉ far J
  -- the far levels
  middle : ∀ s : Side, ∀ y ∈ Icc (ℓ s) (b s), a.f (realPt (s.sign * y)) ∈ far J
  -- the two banks of the slit, run through from the tip
  bank : ∀ s : Side, ∀ y ∈ Ico 0 (ℓ s), ∃ t ∈ Ico (0 : ℝ) 1, a.f (realPt (s.sign * y)) = k.2.run t ∧
    ∀ y' ∈ Icc 0 y, a.f (realPt (s.sign * y')) ∈ k.2.run '' Icc 0 t
  -- off the slit and below the far levels every point is seen once, and so are the end and the tip
  inj : ∀ u ∈ closure half, ∀ v ∈ closure half, a.f u ∉ far J → a.f u ∉ k.2.trace → a.f v = a.f u → v = u
  tip : ∀ v ∈ closure half, a.f v = k.2.start → v = pt 0

/-- Where the gates lie: the core holds all connected sets within the level `4L` which start at the tip, and keeps off
all connected sets beyond `5L` which reach the far levels. -/
structure Placed (J : Junction) (b : Side → ℝ) (Q : Partition 2) : Prop where
  holds : ∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → Q.d.f '' Y ⊆ J.e.near (-(4 * J.L)) →
    Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded
  keeps : ∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ u ∈ W, Q.d.f u ∈ far J) →
    Q.d.f '' W ⊆ (J.e.near (-(5 * J.L)))ᶜ → Disjoint W (fitDom Q)
  -- each gate cuts one interval round a mark out of the line
  rail : ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
    b s < |y| ∨ (|y| < b s ∧ ∀ u ∈ uIcc 0 y, realPt u ∈ fitDom Q)
  zero : ∃ ρ > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) ρ, 0 < z.im → pt z ∈ Q.common
  pole : IGBlueprint.pole ∈ closure Q.common

/-! ### The parts -/

/-- A1. The slit of a chord: reading of `Central` and of `ArrChord.OK`. -/
def SlitStep : Prop := ∀ J : Junction, J.OK → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .free r N₀ B₀ →
  SlitKey J (x.key J .free) ∧ SlitChord J x

/-- A2. Plane topology of a half disc with a slit. The label must be used by some chord: it gives the join. -/
def TopStep : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .free).X J.e c) → ∀ k : Key, SlitKey J k → SlitDomain J k

/-- A3. The chart. -/
def ChartStepA : Prop := ∀ J : Junction, J.OK → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
  ∀ k : Key, SlitKey J k → SlitDomain J k → ∃ (a : ChordData) (b ℓ : Side → ℝ), SlitChart J r k a b ℓ

/-- A4. The charts can be chosen measurably. -/
def MeasStepA : Prop := ∀ J : Junction, J.OK → ∀ r : Side → ℝ, ∃ alt : Key → ChordData, Measurable alt ∧
  ∀ (k : Key) (a : ChordData) (b ℓ : Side → ℝ), SlitKey J k → SlitDomain J k → SlitChart J r k a b ℓ →
    ∃ b' ℓ' : Side → ℝ, SlitChart J r k (alt k) b' ℓ'

/-- A5. The two gates, with constants which do not depend on the key. -/
def GateStepA : Prop := ∀ J : Junction, J.OK → ∀ r : Side → ℝ, ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
  ∀ (k : Key) (a : ChordData) (b ℓ : Side → ℝ), SlitKey J k → SlitDomain J k → SlitChart J r k a b ℓ →
    ∃ (core : SphereMap) (gate : Fin 2 → Gate),
      (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧ Placed J b ⟨a, core, gate⟩ ∧
      ∀ i, |level (a.f (gate i rCenter))| ≤ H

/-- A6. Room in the longer tube, uniformly. -/
def RoomStepA : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .free).X J.e c) →
  (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
  ∀ r : Side → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (k : Key) (a : ChordData) (b ℓ : Side → ℝ), SlitKey J k → SlitDomain J k →
    SlitChart J r k a b ℓ → (J.box .free).X.longer.room a r δ

/-- A7. The later part of the path and the flanks do not reach the core. -/
def CutStepA : Prop := ∀ J : Junction, J.OK → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .free r N₀ B₀ →
  SlitKey J (x.key J .free) → SlitChord J x → SlitDomain J (x.key J .free) →
  ∀ (Q : Partition 2) (b ℓ : Side → ℝ), SlitChart J r (x.key J .free) Q.d b ℓ →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J b Q →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .free).region) ∧
      (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (arrCut J .free x \ acut J (x.key J .free))) ∧
      ∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q → b s < |y| → Q.d.f (realPt y) ∉ arrPath J .free x

/-- A8. Near an arc of the outer tube which follows the chord, the region of the chord is covered by the core. -/
def CoverStepA : Prop := ∀ J : Junction, J.OK → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : ArrChord), x.OK J .free r N₀ B₀ →
  SlitKey J (x.key J .free) → SlitChord J x → SlitDomain J (x.key J .free) →
  ∀ (Q : Partition 2) (b ℓ : Side → ℝ), SlitChart J r (x.key J .free) Q.d b ℓ →
    (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J b Q →
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .free).F.arrivalArc (c.map (x.zoomed J .free).f) →
          ∀ p ∈ (c.map (x.zoomed J .free).f).trace, ∀ᶠ z in 𝓝 p,
            z ∈ (x.zoomed J .free).region → z ∈ Q.d.f '' Q.common

end Lib.N11_4Arv
end IGBlueprint
