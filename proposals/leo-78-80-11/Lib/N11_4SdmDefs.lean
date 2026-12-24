import IGBlueprint.Lib.N11_4SdmTop
import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N11_4SdaDefs
import IGBlueprint.Lib.N11_4Rdm2Defs

/-! # Node 11.4, the middle of a walk: the states between two strokes, the strokes, and what is seen from a gate

One text for both walks (`Φ.i`). The path between the boxes is drawn in strokes. A stroke starts on the box of the shield label (`fresh`, the first
stroke at a boxed end) or at a mark of the wall (`launch`), and stops at the first gate of the other box or at a point of the flank where the reading
is `≤ -2`; from there the walk follows the flank to the next mark or to the other end. `idle`: a walk which only follows the flank; its chord is
fictitious and serves to name the field.

The domain `d` is a VARIABLE of a state (`Pt`), as in `N11_4RgdDefs`; all readings of its boundary are given explicitly (`rdg`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda

variable {A : Scheme}

/-! ### The states -/

inductive Mode | fresh | launch | idle
deriving DecidableEq

/-- A state: the middle, the first walk (a dummy for the first walk itself), the two pieces up to the box, the path from there, the domain. -/
structure Pt where
  x : Curve
  y : Curve
  μ : Mode
  u : Curve × Curve
  m : Curve
  d : ChordData

namespace Pt

/-- The path so far; for an idle walk the part up to the launch point of the fictitious chord. -/
def P (z : Pt) : Curve := (way z.u z.m).through {z.d.launch}

/-- The environment which is seen. -/
def env (Φ : Strand A) (z : Pt) : Env := (Φ.view z.x z.y, z.u)

/-- What the reference may depend on. -/
def rf (Φ : Strand A) (z : Pt) : Ref × Curve := (see (z.env Φ), z.m)

end Pt

section
variable (Φ : Strand A)

/-- The flank on the side of the walk. -/
def wal (y : Curve) : Set Sph := (flk Φ default y Φ.s).trace

/-- The reading of the walk at the point `q` of the flank on its side. For the second walk it is the REMAINING wall: where the first walk has touched a ray
with a positive weight nothing is left. -/
def rdg (q : Sph) : ℝ :=
  if Φ.i then -2 + Φ.u.val ‖value q‖ else if q ∈ closure Φ.s.physicalRay then -2 + max 0 (-Φ.u.val ‖value q‖) else -2

/-- The points of the flank where a stroke stops: just after them the wall has nothing left. For the second walk "after" is towards the point `0`. -/
def ded (y : Curve) : Set Sph := {q | if Φ.i then rdg Φ q ≤ -2 else
  q ∈ closure Φ.s.physicalRay → ∀ᶠ r : ℝ in 𝓝[<] ‖value q‖, realPt (Φ.s.sign * r) ∈ wal Φ y → rdg Φ (realPt (Φ.s.sign * r)) ≤ -2}

/-- The window of an end, without jumps of the wall. -/
def wnd (e : End) : Set Sph := e.near (Φ.h e - 40 * Φ.L)

/-- The part of the window which a path keeps off before it comes to the end for good. -/
def core (e : End) : Set Sph := e.near (Φ.h e - (if Boxed Φ.i e Φ.u then 6 else 40) * Φ.L)

/-- The middle and the first walk are those of the test. -/
structure Around (x y : Curve) : Prop where
  mid : x ∈ Φ.mids false
  dummy : Φ.i = true → y = default
  first : Φ.i = false → y ∈ FirstTest Φ.C Φ.p Φ.L Φ.D Φ.s

/-- What `Strand.Mid` asks near the first end, for a path `m` from the box. -/
structure Sofar (y : Curve) (u : Curve × Curve) (m : Curve) : Prop where
  boxed : Boxed Φ.i Φ.a Φ.u →
    startIn {c | ∃ c' ∈ Φ.F₀.K, c.Prefix c'} Φ.a (20 * Φ.L) (15 * Φ.L) ((zoomEnd Φ.a (Φ.h Φ.a) u.1).join (zoomEnd Φ.a (Φ.h Φ.a) m)) ∧
      Disjoint (zoomEnd Φ.a (Φ.h Φ.a) m).trace (interior (Φ.F₀.F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3/2 ∧ |z.im| ≤ 2}))
  free : ¬Boxed Φ.i Φ.a Φ.u → ∃ d, d.Prefix m ∧ Disjoint (m.after d).trace (wnd Φ Φ.a) ∧
    (Flat Φ.i Φ.a Φ.u → d.trace ⊆ closure Φ.s.physicalRay) ∧
    (Twin Φ.i Φ.a Φ.u → d.Prefix ((Φ.a.outward y).after (Φ.path (Φ.a.outward y))))

/-- The path from the first end up to the state: it lies between the flank and the middle. -/
structure Way (x y : Curve) (u : Curve × Curve) (m : Curve) : Prop where
  simple : (way u m).Simple
  start : (way u m).start = Φ.a.turn (pt 0)
  off : Disjoint (way u m).trace x.openTrace
  dep : Φ.Dep y (way u m)
  front : Φ.front (way u m) = u

/-- The readings of a chord at the boundary points which lie in `Z`: the middle, the flank off the path, the path off the flank, and the
intervals of the flank along which the path has run. -/
structure Readings (Z : Set Sph) (z : Pt) : Prop where
  mid : ∀ t : Side, ∀ v ∈ t.ray, z.d.f (realPt v) ∈ Z → z.d.f (realPt v) ∈ z.x.openTrace → z.d.w.cum t |v| = avoid Φ.k
  flank : ∀ t : Side, ∀ v ∈ t.ray, v ∉ z.d.w.marks → z.d.f (realPt v) ∈ Z → z.d.f (realPt v) ∈ wal Φ z.y → z.d.f (realPt v) ∉ z.P.trace →
    z.d.w.cum t |v| = rdg Φ (z.d.f (realPt v))
  path : ∀ t : Side, ∀ v ∈ t.ray, z.d.f (realPt v) ∈ Z → z.d.f (realPt v) ∈ z.P.trace → z.d.f (realPt v) ∉ wal Φ z.y → z.d.w.cum t |v| = 0
  both : ∀ t : Side, ∀ a b : ℝ, Ioo a b ⊆ t.ray → (∀ v ∈ Ioo a b, z.d.f (realPt v) ∈ Z ∩ z.P.trace ∩ wal Φ z.y) →
    ∀ v ∈ Ioo a b, v ∉ z.d.w.marks → z.d.w.cum t |v| = -2 - rdg Φ (z.d.f (realPt v))

/-- **A state**: the walk is about to draw a stroke in the domain `d`. -/
structure Ready (N₀ : ℕ) (B₀ : ℝ) (z : Pt) : Prop where
  around : Around Φ z.x z.y
  way : Way Φ z.x z.y z.u z.m
  /-- the lane between the two flanks -/
  lane : ∃ φ V, N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V ∧ (N11_4Sda.way z.u z.m).trace ⊆ closure V ∧ z.d.region ⊆ V
  good : z.d.good
  bounded : z.d.bounded N₀ B₀
  goal : z.d.goal = Φ.b.turn (pt 0)
  region : IsComp (half \ ((⋃ t, (flk Φ z.x z.y t).trace) ∪ z.P.trace)) z.d.region
  banks : ∀ t, bank z.d.f t ⊆ (flk Φ z.x z.y (departSide Φ.a t)).trace ∪ z.P.trace
  /-- an idle walk is read down to half of the way, since the gates see down to any fixed depth -/
  readings : Readings Φ (if z.μ = .idle then Φ.a.near (Φ.D / 2) ∪ Φ.b.near (Φ.D / 2) else univ) z
  /-- marks near the ends: only at the end point, and at a boxed end where the path has touched the flank -/
  clean : ∀ v ∈ z.d.w.marks, v ≠ 0 → (z.d.f (realPt v) ∈ wnd Φ Φ.a → z.d.f (realPt v) = Φ.a.turn (pt 0) ∨
    (Boxed Φ.i Φ.a Φ.u ∧ z.d.f (realPt v) ∈ z.P.trace ∩ wal Φ z.y)) ∧ z.d.f (realPt v) ∉ core Φ Φ.b
  /-- the path so far begins where the crossing ends -/
  link : z.m.start = z.u.1.finish
  /-- a stroke does not run along the flank -/
  thin : Boxed Φ.i Φ.a Φ.u → ∀ v w : ℝ, v < w → (∀ r ∈ Ioo v w, z.d.f (realPt r) ∈ wnd Φ Φ.a) →
    ∃ r ∈ Ioo v w, z.d.f (realPt r) ∉ z.P.trace ∩ wal Φ z.y
  fresh : z.μ = .fresh → Boxed Φ.i Φ.a Φ.u ∧ z.m = Curve.const z.u.1.finish ∧ z.d.launch = z.u.1.finish
  launch : z.μ = .launch → z.d.launch = z.m.finish ∧ z.m.finish ∈ wal Φ z.y ∧ z.m.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Sofar Φ z.y z.u z.m ∧
    Disjoint z.m.trace (core Φ Φ.b)
  idle : z.μ = .idle → ¬Boxed Φ.i Φ.a Φ.u ∧ ¬Boxed Φ.i Φ.b Φ.u ∧ z.m.trace ⊆ wal Φ z.y ∧ z.m.finish ∈ Φ.V Φ.b ∧ z.d.launch ∈ z.m.trace ∧
    z.d.launch ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Sofar Φ z.y z.u z.m

/-! ### The strokes -/

/-- **A stroke** `σ` from the state `z`: it stops at the first gate of the other box, or at the first point of the flank with reading `≤ -2`. -/
structure Stroke (z : Pt) (σ : Curve) : Prop where
  simple : σ.Simple
  start : σ.start = z.d.launch
  stage : ∃ (a : Stage) (t : ℝ≥0), N11_1FinDefs.Fine z.d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ (a.segment t).map z.d.f = σ
  inside : σ.openTrace ⊆ z.d.region ∪ wal Φ z.y
  mid : Disjoint σ.trace z.x.openTrace
  meet : σ.trace ∩ z.P.trace ⊆ {σ.start}
  first : σ.trace ∩ (Φ.V Φ.b ∪ (wal Φ z.y ∩ (ded Φ z.y \ {σ.start}))) ⊆ {σ.finish}
  sofar : Sofar Φ z.y z.u (z.m.join σ)
  /-- it ends at the first gate of the other box, or at the flank -/
  stop : (Boxed Φ.i Φ.b Φ.u ∧ σ.finish ∈ Φ.V Φ.b ∧ Φ.Mid z.y (way z.u (z.m.join σ)) ∧ Φ.arc (way z.u (z.m.join σ)) = z.m.join σ) ∨
    (σ.finish ∈ wal Φ z.y ∧ σ.finish ∈ ded Φ z.y ∧ σ.finish ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b ∧ Disjoint σ.trace (core Φ Φ.b))
  /-- an idle walk draws no stroke; there `z.m.join σ` joins two curves which do not meet, and `sofar` says nothing -/
  busy : z.μ ≠ .idle

/-- The way `w` along the flank does not go back towards the first end: on the clock of the flank no point of it comes before its start. -/
def Onward (y w : Curve) : Prop :=
  ∀ t₀ ∈ unitInterval, ∀ t ∈ unitInterval, (Φ.a.outward (flk Φ default y Φ.s)).run t₀ = w.start →
    (Φ.a.outward (flk Φ default y Φ.s)).run t ∈ w.trace → t₀ ≤ t

/-- The path after a stroke: where the stroke has stopped at the flank the walk follows it, onward. -/
def Follow (z : Pt) (σ m' : Curve) : Prop :=
  (σ.finish ∈ Φ.V Φ.b ∧ m' = z.m.join σ) ∨
    ∃ w : Curve, w.start = σ.finish ∧ (w.trace ⊆ wal Φ z.y ∧ Onward Φ z.y w) ∧ σ.finish ∉ Φ.V Φ.b ∧ m' = (z.m.join σ).join w

/-- The arc is over: it has come to the other end as `Strand.Mid` asks, and the whole path is simple. -/
def Over (y : Curve) (u : Curve × Curve) (m : Curve) : Prop := (way u m).Simple ∧ Φ.Mid y (way u m) ∧ Φ.front (way u m) = u ∧ Φ.arc (way u m) = m

/-- The stroke with which a chord begins. -/
def pick (z : Pt) (c : Curve) : Curve := if h : ∃ σ, Stroke Φ z σ ∧ σ.Prefix c then h.choose else c

/-- The law of the stroke. -/
def strokeLaw (z : Pt) : Measure Curve := ((z.d.law Φ.k).restrict {c | ∃ σ, Stroke Φ z σ ∧ σ.Prefix c}).map (pick Φ z)

/-- What the gates may depend on: the two flanks near both ends, and the crossing. -/
def key (z : Pt) : Key × Key :=
  ((fun t => Φ.J₀.nearArc (Φ.J₀.deep Φ.D₀) (flk Φ z.x z.y t), z.u.1), (fun t => Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) (flk Φ z.x z.y t), default))

end

/-! ### Borel families of states -/

/-- The states `S q` are Borel functions of `q` on `V`. -/
structure BorelPt {Z : Type} [MeasurableSpace Z] (V : Set Z) (S : Z → Pt) : Prop where
  curves : ∃ c : Z → (Curve × Curve) × ((Curve × Curve) × Curve), Measurable c ∧ ∀ q ∈ V, (((S q).x, (S q).y), ((S q).u, (S q).m)) = c q
  word : ∃ w : Z → Word, Measurable w ∧ ∀ q ∈ V, (S q).d.w = w q
  chart : ∃ f : Z × Sph → Sph, Measurable f ∧ ∀ q ∈ V, EqOn (S q).d.f (fun p => f (q, p)) (closure half)

/-! ### What is seen from a gate -/

/-- `g` is the chord `d` after an initial part of the stroke `σ` (possibly none). -/
def AfterPart (d : ChordData) (σ : Curve) (g : ChordData) : Prop :=
  g = d ∨ ∃ (a : Stage) (t : ℝ≥0), N11_1FinDefs.Fine d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ ((a.segment t).map d.f).Prefix σ ∧
    g = ⟨a.reword d.w t, d.f ∘ a.zipChart t⟩

/-- The part of the domain `U` which is seen from `c` in the band of radius `r`. -/
def seenOf (U : Region) (c : Sph) (r : ℝ) : Region := connectedComponentIn (U ∩ band (level c) r) c

/-- On the boundary of `O`, seen in the chords `g`, `g'`, one reads the same heights in the same order, inside the band. -/
def SameRim (k : ℝ) (c : Sph) (r : ℝ) (O : Region) (g g' : ChordData) : Prop :=
  let T := InverseOn g'.f half ∘ g.f
  let W := half ∩ g.f ⁻¹' O
  (∀ v v' : ℝ, (𝓝[W] realPt v).NeBot → g.f (realPt v) ∈ interior (band (level c) r) → Tendsto T (𝓝[W] realPt v) (𝓝 (realPt v')) →
    v ∉ g.w.marks → v' ∉ g'.w.marks → g.w.heights k v = g'.w.heights k v') ∧
  ∀ v₁ v₂ v₁' v₂' : ℝ, (𝓝[W] realPt v₁).NeBot → (𝓝[W] realPt v₂).NeBot → g.f (realPt v₁) ∈ interior (band (level c) r) →
    g.f (realPt v₂) ∈ interior (band (level c) r) → Tendsto T (𝓝[W] realPt v₁) (𝓝 (realPt v₁')) →
    Tendsto T (𝓝[W] realPt v₂) (𝓝 (realPt v₂')) → v₁ < v₂ → v₁' < v₂'

/-- The points of the line which are seen from `O` in the chords `g`, `g'` lie on the same side of the first point. -/
def SameSide (c : Sph) (r : ℝ) (O : Region) (g g' : ChordData) : Prop :=
  ∀ v v' : ℝ, (𝓝[half ∩ g.f ⁻¹' O] realPt v).NeBot → g.f (realPt v) ∈ interior (band (level c) r) →
    Tendsto (InverseOn g'.f half ∘ g.f) (𝓝[half ∩ g.f ⁻¹' O] realPt v) (𝓝 (realPt v')) → v ≠ 0 → v' ≠ 0 → (v < 0 ↔ v' < 0)

/-- `g` is the chord `d` after an initial part of the stroke `σ` (possibly none), and `τ` is the rest of the stroke. -/
def CutAt (d : ChordData) (σ : Curve) (g : ChordData) (τ : Curve) : Prop :=
  (g = d ∧ τ = σ) ∨ ∃ (a : Stage) (t : ℝ≥0), N11_1FinDefs.Fine d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ ((a.segment t).map d.f).finish = τ.start ∧
    σ = ((a.segment t).map d.f).join τ ∧ g = ⟨a.reword d.w t, d.f ∘ a.zipChart t⟩

/-- **Seen twins.** The chords `d`, `d'` after the strokes `σ`, `σ'` cannot be told apart from the point `c` up to the distance `r` of levels.
* `rest`: either one sees the same domain, which the strokes miss, with the same heights on its boundary, in the same order. The strokes may be of
  different kinds: a part of the boundary for one can be a part of the stroke for the other, and a part of the flank on the one side of the first point can
  be on the other side for the other.
* `strands`: after a part of either stroke one sees the same domain off the rests `τ`, `τ'`, with the same heights and SIDES on its boundary, and the parts of
  the rests on its boundary match. (Without the sides it is false: a stroke which turns once more round the gate has heights which differ by a full turn.
  The parts are needed since the last strokes of two walks can begin at different visits.) -/
inductive Twn (k : ℝ) (c : Sph) (r : ℝ) (d : ChordData) (σ : Curve) (d' : ChordData) (σ' : Curve) : Prop
  | rest (g g' : ChordData) (h : AfterPart d σ g) (h' : AfterPart d' σ' g') (mem : c ∈ seenOf g.region c r)
      (same : seenOf g.region c r = seenOf g'.region c r) (off : Disjoint (seenOf g.region c r) σ.trace)
      (off' : Disjoint (seenOf g.region c r) σ'.trace) (rim : SameRim k c r (seenOf g.region c r) g g')
  | strands (g g' : ChordData) (τ τ' : Curve) (h : CutAt d σ g τ) (h' : CutAt d' σ' g' τ') (mem : c ∈ seenOf (g.region \ τ.trace) c r)
      (same : seenOf (g.region \ τ.trace) c r = seenOf (g'.region \ τ'.trace) c r) (rim : SameRim k c r (seenOf (g.region \ τ.trace) c r) g g')
      (side : SameSide c r (seenOf (g.region \ τ.trace) c r) g g') (arcs : OrderedMatch (closure (seenOf (g.region \ τ.trace) c r)) τ τ')

end IGBlueprint.Lib.N11_4Sdm
