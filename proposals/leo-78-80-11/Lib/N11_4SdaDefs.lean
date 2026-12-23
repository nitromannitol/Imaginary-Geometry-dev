import IGBlueprint.Lib.N11_4SdaWkd
import IGBlueprint.Lib.N11_4SdeMid
import IGBlueprint.Lib.N11_4RgdDefs
import IGBlueprint.Lib.S2_N11_4StageChart

/-! # Node 11.4, the walk side: `ArrPart`, the arrival of a walk, cut into parts

One text for both walks (`Φ.i`). At an end without a box (`¬Boxed`) nothing is drawn any more: `StayStep`. At a boxed end the walk is in the middle of a stroke.
The stroke began at a cursor `c` of a pass (`St`: the tip is on the line), with the chord `g = tidyData φ c`; after the path back `b` in this chord the domain is `d`.
`g`, `b`, `d` are variables, as in `N11_4RgdDefs`.

* `OkStepW` (geometry): at a point of `PlacedW` the chord `chd` is a chord of `ArrChord.OK` at the shape `walk s`, with the clauses the comparison needs.
* `GoodStepW` (measure): almost every point is in an ANALYTIC set of such points, on which the law of the rest is a Borel kernel.
* `CarryStepW` (paths): records which match, with the same missing ends, give flanks and paths which match, and the same key.
* `MatchStepW` (geometry): as `N11_4Rdr.MatchStep`, for walks. The reading along a flank may depend on the point (`ρ`): the first walk may leave the wall.

`N11_4SdaRoot` proves `ArrPart AdmUsedK i k p` from the parts. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sda
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rgd
open IGBlueprint.Lib.N7_3Fin (St)
open Strand (Based)

variable {A : Scheme}

/-! ### The chord of the arrival -/

section
variable (Φ : Strand A) (x y : Curve)

/-- The two flanks of a walk: the middle, and on its own side the wall (first walk) or the first walk (second walk). -/
def flk (t : Side) : Curve := if t = Φ.s then (if Φ.i then alongRay Φ.s else y) else x

/-- The whole path so far. -/
def way (u : Curve × Curve) (m : Curve) : Curve := (u.2.join u.1).join m

/-- The height of the box at the end `b`. -/
def ht : ℝ := Φ.J₁.deep Φ.D₁

/-- The chord of the arrival with the domain `d`. -/
def chd (u : Curve × Curve) (m : Curve) (d : ChordData) : ArrChord := ⟨Φ.D₁, d, flk Φ x y, way u m⟩

/-- The key of the arrival, read from the flanks and the arc. -/
def keyOf (m : Curve) : Key := (fun t => Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y t), Φ.J₁.nearSlit (ht Φ) m)

/-- The law of the rest in the domain `d`, in the coordinates of the box, through its outer tube. -/
def awl (d : ChordData) : Measure Curve := Φ.F₁.F.outer.complete (zoomData Φ.J₁.e (ht Φ) d) Φ.k

end

/-! ### Where the walk is when it comes to the box -/

/-- The chart of the pocket beside the middle `x`. -/
def pch (s : Side) (x : Curve) : SphereMap := (incident x s.sign).chart

/-- The first walk is the picture of `a`; beside `a` the second pass has the chart `pch s x ∘ (incident a s.opp.sign).chart ∘ exchange` and the wall `v.flip`
(`Pass.down`; `v` is the wall which the first pass has left, `Pass.describes`). -/
structure Beside (s : Side) (u : Wall) (x y a : Curve) (v : Wall) : Prop where
  chord : halfChord a
  simple : a.Simple
  off : Disjoint a.trace s.opp.physicalRay
  pocket : (incident a s.opp.sign).ofChord a
  base : (incident a s.opp.sign).base = s.opp.physicalRay
  map : a.map (pch s x) = y
  valid : v.valid
  steps : ∀ i, v.diff i ≠ 0
  wall : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r =
    if (∀ᶠ q in 𝓝 r, (incident a s.opp.sign).chart (realPt (s.sign*q)) ∈ s.physicalRay)
    then (u.inSide (incident x s.sign)).val |(incident a s.opp.sign).atReal (s.sign*r)| else 0

/-- The stroke which began at the cursor `c` has drawn `z`, with the path back `b`, and stops at the gate: the whole path is `P`, the domain `d`. -/
structure Stroke (Φ : Strand A) (φ : SphereMap) (c : Cursor) (P : Curve) (d : ChordData) (z b : Curve) : Prop where
  ready : c.w.ready
  gate : GateBy (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) Φ.F₁.F.box.v (zoomEnd Φ.J₁.e (ht Φ) z) b
  path : P = (strokePath φ c).join z
  dom : d = zoomData Φ.J₁.e (-(ht Φ)) (IGBlueprint.Lib.N11_4Rgd.slit (zoomData Φ.J₁.e (ht Φ) (tidyData φ c)) b)

/-- The way the walk is drawn: a stroke of the first or of the second pass beside `x`. -/
structure Drawn (Φ : Strand A) (x y P : Curve) (d : ChordData) : Prop where
  up : Φ.i = true → ∃ (h : HField) (c : Cursor) (z b : Curve),
    St Φ.k Φ.s (Φ.u.inSide (incident x Φ.s.sign)) h c ∧ Stroke Φ (pch Φ.s x) c P d z b
  down : Φ.i = false → ∃ (a : Curve) (v : Wall) (h : HField) (c : Cursor) (z b : Curve), Beside Φ.s Φ.u x y a v ∧
    St Φ.k Φ.s.opp v.flip h c ∧ Stroke Φ (pch Φ.s x ∘ (incident a Φ.s.opp.sign).chart ∘ exchange) c P d z b

/-- In `Z` no interval of the boundary lies on the path and on the wall at once. -/
def Thin (Z : Set Sph) (s : Side) (x : ArrChord) : Prop :=
  ∀ a b : ℝ, a < b → (∀ v ∈ Ioo a b, x.d.f (realPt v) ∈ Z) → ∃ v ∈ Ioo a b, x.d.f (realPt v) ∉ x.P.trace ∨ x.d.f (realPt v) ∉ closure s.physicalRay

/-- **A point of the arrival**: the middle, the first walk, a walk `c` with the crossing, the first part and the arc given, and the stroke which is under way. -/
structure PlacedW (Φ : Strand A) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData) : Prop where
  mid : x ∈ Φ.mids false
  first : Φ.i = false → y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s ∧ Disjoint y.trace x.openTrace ∧ y.trace ⊆ closure (onSphere (incident x Φ.s.sign).dom)
  walk : ∃ c : Curve, c.Simple ∧ halfChord (if Φ.i then c else c.rev) ∧ Disjoint c.trace x.openTrace ∧
    c.trace ⊆ closure (onSphere (incident x Φ.s.sign).dom) ∧ Φ.Mid y c ∧ Φ.front c = u ∧ Φ.arc c = m
  drawn : Drawn Φ x y (way u m) d
  thin : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → Thin (Φ.J₁.e.near (ht Φ - R)) Φ.s (chd Φ x y u m d)

/-! ### What the comparison needs of the chord -/

/-- The readings in `Z`: off the path those of `ρ`, at the points of the path which are not on the wall nothing. -/
structure Reads (Z : Set Sph) (s : Side) (ρ : Side → Sph → ℝ) (x : ArrChord) : Prop where
  flank : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∉ x.P.trace → x.d.w.cum t |v| = ρ t (x.d.f (realPt v))
  path : ∀ t : Side, ∀ v ∈ t.ray, x.d.f (realPt v) ∈ Z → x.d.f (realPt v) ∈ x.P.trace → x.d.f (realPt v) ∉ closure s.physicalRay → x.d.w.cum t |v| = 0

/-- What `ArrChord.OK` does not say on the flanks and the path. -/
structure Tidy (J : Junction) (x : ArrChord) : Prop where
  half : x.P.trace ⊆ closure half
  aim : J.e.turn (pt 0) ∉ x.P.trace
  apart : ∀ q ∈ (x.c .left).trace, q ∈ (x.c .right).trace → q = pt 0 ∨ q = pole

/-- What the arrival needs of a point. -/
structure FineW (Φ : Strand A) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (ρ : Side → Sph → ℝ) (x y : Curve) (u : Curve × Curve) (m : Curve) (d : ChordData) : Prop where
  ok : OKW Φ.J₁ (.walk Φ.s) (chd Φ x y u m d) r N₀ B₀
  tidy : Tidy Φ.J₁ (chd Φ x y u m d)
  reads : ∀ R : ℝ, 0 ≤ R → Φ.p.clearEnds (Φ.D - 2*R) → Reads (Φ.J₁.e.near (ht Φ - R)) Φ.s ρ (chd Φ x y u m d)
  slit : Φ.J₁.nearSlit (ht Φ) (way u m) = Φ.J₁.nearSlit (ht Φ) m
  ray : Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ x y Φ.s) = Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (alongRay Φ.s)

/-! ### The parts -/

/-- The path along the wall from the height `h` to the end `e`. -/
def rayTail (e : End) (s : Side) (h : ℝ) : Curve := ((e.outward (alongRay s)).through (extendedLevel e h)).rev

/-- **Part 0**: at an end without a box almost every walk which has come to the gate goes on as the label asks; along the wall the rest is one fixed path.
The pieces are measurable almost everywhere (as in `JoinHolds.meas`), and the event `Mid` is null measurable (it is analytic). -/
def StayStep (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ¬Boxed i (endB i) (p.wall s) → ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, AEMeasurable Φ.pieces (Φ.run x y) ∧
        NullMeasurableSet {c | Φ.Mid y c} (Φ.run x y) ∧ ∀ᵐ c ∂Φ.run x y, Φ.Mid y c →
        Φ.Arr y c ∧ (Flat i (endB i) (p.wall s) → Φ.tail c = rayTail (endB i) s (Φ.h (endB i)))

/-- **Part 1** (geometry). -/
def OkStepW (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ (Dm : ℝ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (ρ : Side → Sph → ℝ), (∀ t, -2 < r t) ∧
      ∀ (C : Copy A) (D D₀ D₁ : ℝ), let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∀ x y u m d, PlacedW Φ x y u m d → FineW Φ r N₀ B₀ ρ x y u m d

/-- **Part 2** (measure). `κ` is in the coordinates of the box; the rest of the walk is its picture. -/
def GoodStepW (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ Dm : ℝ, ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∃ (κ : Kernel ((View × (Curve × Curve)) × Curve) Curve) (G : Set ((View × (Curve × Curve)) × Curve)), IsFiniteKernel κ ∧ Ana G ∧
        (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (∀ᵐ z ∂Φ.law₁ x y, ((Φ.view x y, z.1), z.2) ∈ G) ∧
          Φ.law₂ x y = Φ.law₁ x y ⊗ₘ ((κ.map (zoomEnd J₁.e (-(ht Φ)))).comap (fun z : (Curve × Curve) × Curve => ((Φ.view x y, z.1), z.2)) (by fun_prop))) ∧
        ∀ q ∈ G, ∃ x y d, PlacedW Φ x y q.1.2 q.2 d ∧ q.1.1 = Φ.view x y ∧ κ q = awl Φ d

/-- **Part 3** (paths). -/
def CarryStepW (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, N11_4Gek.AdmUsedK p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    Boxed i (endB i) (p.wall s) → ∃ Dm Rc : ℝ, 0 < Rc ∧ ∀ (C : Copy A) (D D₀ D₁ : ℝ),
      let Φ : Strand A := ⟨k, p, L, i, s, C, D, J₀, J₁, D₀, D₁⟩
      Φ.OK Dm → ∀ R : ℝ, 0 ≤ R → p.clearEnds (D - 2*(R + Rc)) → ∀ x y x' y' u m m' d d', PlacedW Φ x y u m d → PlacedW Φ x' y' u m' d' →
        (Φ.view x y).2 = (Φ.view x' y').2 → Φ.Match (R + Rc) (Φ.view x y).1 (Φ.view x' y').1 (u.1.join m) (u.1.join m') →
        (∀ t, OrderedMatch (J₁.e.near (ht Φ - R)) (flk Φ x y t) (flk Φ x' y' t)) ∧
        OrderedMatch (J₁.e.near (ht Φ - R)) (way u m) (way u m') ∧ keyOf Φ x y m = keyOf Φ x' y' m'

/-- Two chords with the readings of `ρ`, whose flanks and paths match in `Z`. -/
structure Meet (Z : Set Sph) (s : Side) (ρ : Side → Sph → ℝ) (x y : ArrChord) : Prop where
  reads : Reads Z s ρ x
  reads' : Reads Z s ρ y
  thin : Thin Z s x
  thin' : Thin Z s y
  flanks : ∀ t, OrderedMatch Z (x.c t) (y.c t)
  paths : OrderedMatch Z x.P y.P

/-- **Part 4** (geometry). -/
def MatchStepW : Prop :=
  ∀ (J : Junction) (s : Side), J.OK → J.allows (.walk s) → (∃ c, Uses (J.box (.walk s)).X J.e c) → ∀ (r : Side → ℝ), (∀ t, -2 < r t) →
    ∀ (ρ : Side → Sph → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (B δ H : ℝ), 0 < B → 0 < δ → 0 < H → ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧
      ∀ x y : ArrChord, OKW J (.walk s) x r N₀ B₀ → OKW J (.walk s) y r N₀ B₀ → Tidy J x → Tidy J y →
      Meet (J.e.near (x.height J (.walk s) - R')) s ρ x y → x.D = y.D →
      ∀ A D : Comparison 2, arrivalW (J.box (.walk s)).F A r N B δ H → arrivalW (J.box (.walk s)).F D r N B δ H →
        A.before.d = x.zoomed J (.walk s) → D.before.d = y.zoomed J (.walk s) → A.alt.d = D.alt.d →
        (∀ i, EqOn (A.before.place i) (D.before.place i) withRails) → N11_4Rdr.NearAt A D R

/-- The parts of the arrival of one walk. -/
structure Steps (i : Bool) (k : ℝ) (p : Profile) : Prop where
  stay : StayStep i k p
  ok : OkStepW i k p
  good : GoodStepW i k p
  carry : CarryStepW i k p

end IGBlueprint.Lib.N11_4Sda
