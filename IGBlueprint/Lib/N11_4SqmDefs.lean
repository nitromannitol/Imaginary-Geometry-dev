import IGBlueprint.Lib.N11_4SqmTxt
import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, the middle of a walk, `SetStepB` (the second end, gate `2`): the cut

Everything is read in the coordinates of the shields at the end `b`, and curves run away from `b` (`hat`). Of each bank one takes the piece from the last visit
of the gate `v` of its label (or, on the wall, from a fixed level) up to the first visit of a fixed level: `rdX`, `rdY`, functions of the keys.

* `NestStep`: the sets `N`, `C`. Labels and plane topology; no copy, no chord.
* `ReadXStep`, `ReadYStep`: the pieces of the two banks. Labels and records; no topology.
* `LineStep`: the line of the chart sees the two pieces in order. One chord, no labels.
`setStepB_of` (N11_4SqmTop) proves `SetStepB` from them. The path is treated in N11_4SqmPth. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg
open Strand (Based)

/-! ### The pieces of the two banks -/

/-- `a` is the piece of `c` over `[σ, τ]`; before it `c` lies in `N`, after it in `C`. -/
structure Slab (N C : Set Sph) (c a : Curve) (σ τ : ℝ) : Prop where
  pos : 0 < σ
  lt : σ < τ
  hi : τ < 1
  eq : a = c.part σ τ
  inN : ∀ r ∈ Icc 0 σ, c.run r ∈ N
  inC : ∀ r ∈ Icc τ 1, c.run r ∈ C

section
variable (J : Junction) (s : Side) (tw bx : Prop)

/-- The offset of the middle against the shields: `0` or `-L`. -/
def off : ℝ := (J.a : ℝ) * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L

/-- The level at which the piece of the wall begins. At a boxed end the strokes may touch the wall below `5L`; else the record begins at `0`. -/
def rayTop : ℝ := if bx then 11 / 2 * J.L else 0

/-- The piece of the wall from the level `rayTop` to `-6L`. -/
def rayArc : Curve :=
  ((J.e.outward (alongRay s)).after ((J.e.outward (alongRay s)).through (extendedLevel J.e (rayTop J bx)))).through (extendedLevel J.e (-(6 * J.L)))

/-- The piece of the middle, read from the key: from its last `v` to the level `-9L`. -/
def rdX (n : Curve) : Curve :=
  (movedTo J.e (off J) ((J.A.mid J.i).B.fromV (movedTo J.e (-off J) n))).through (extendedLevel J.e (-(9 * J.L)))

/-- The piece of the flank: where the first walk uses the label, from its last `v` to the level `-8L`; else the piece of the wall. -/
def rdY (n : Curve) : Curve := if tw then ((J.A.edge J.h s).B.fromV n).through (extendedLevel J.e (-(8 * J.L))) else rayArc J s bx

/-- **The two sets**: `N` holds the end of both banks up to the pieces, `C` all levels beyond `6L` and, if the walk has a box here, the arcs of its label. -/
structure Nest (N C : Set Sph) (K₁ K₂ : Set Curve) : Prop where
  setup : Setup N C K₁ K₂
  top : ∀ p ∈ closure half, p ∈ J.e.near (11 / 2 * J.L) → p ∈ N
  low : ∀ p ∈ closure half, p ∉ J.e.near (-(6 * J.L)) → p ∈ C
  box : bx → ∀ c ∈ J.edgeK J.h s, c.finish ∉ J.e.near (-(20 * J.L)) → c.trace ⊆ C
  mid : ∀ c, Uses (J.A.mid J.i) J.e c → (movedTo J.e (off J) ((J.A.mid J.i).B.toV (J.e.outward c))).trace ⊆ N
  edge : tw → ∀ c, Uses (J.A.edge J.h s) J.e c → ((J.A.edge J.h s).B.toV (J.e.outward c)).trace ⊆ N
  ray : ¬tw → ∀ q ∈ closure s.physicalRay, q ∈ J.e.near (rayTop J bx) ∪ extendedLevel J.e (rayTop J bx) → q ∈ N
  mem₁ : ∀ c ∈ J.midK J.i, movedTo J.e (off J) c ∈ K₁
  mem₂ : (tw → J.edgeK J.h s ⊆ K₂) ∧ (¬tw → rayArc J s bx ∈ K₂)

end

/-- **B1. The sets exist.** The pieces before the gates contain the end point, so their union with the levels beyond `5.5L` is connected; the arcs of the label
of the walk come from the levels beyond `20L`. By `Central.mixed`, `Staged`, `Through` the two closures are disjoint; then both are fattened. -/
def NestStep : Prop := ∀ (J : Junction) (s : Side) (tw bx : Prop), J.OK → (∃ c, Uses (J.A.mid J.i) J.e c) →
  (∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ c, Uses (J.A.edge J.h t) J.e c) → (tw ∨ bx → J.e.wallValue (J.p.wall s) ≠ 0) → ¬(tw ∧ bx) →
    ∃ (N C : Set Sph) (K₁ K₂ : Set Curve), Nest J s tw bx N C K₁ K₂

section
variable {A : Scheme} (Φ : Strand A)

/-- A bank in the coordinates of the shields at the end `b`, running away from `b`. -/
def hat (c : Curve) : Curve := zoomEnd Φ.b (Φ.h Φ.b) (Φ.b.outward c)

/-- The key of a bank at the end `b`. -/
def nk (c : Curve) : Curve := Φ.J₁.nearArc (Φ.J₁.deep Φ.D₁) c

/-- Nothing comes back: after a level beyond `8L` the levels stay beyond `6L`. -/
def Stays (c : Curve) : Prop := ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → c.run u ∉ Φ.b.near (-(8 * Φ.L)) → c.run v ∉ Φ.b.near (-(6 * Φ.L))

/-- The piece of the middle. -/
structure ReadX (N C : Set Sph) (K₁ : Set Curve) (x : Curve) : Prop where
  slab : ∃ σ τ, Slab N C (hat Φ x) (rdX Φ.J₁ (nk Φ x)) σ τ
  ini : Ini K₁ (rdX Φ.J₁ (nk Φ x))
  seen : up Φ Φ.b '' (rdX Φ.J₁ (nk Φ x)).trace ⊆ (Φ.C.middle Φ.L Φ.D false x).trace

/-- The piece of the flank `c` on the side of the walk; `y` is the first walk. -/
structure ReadY (N C : Set Sph) (K₂ : Set Curve) (y : Curve) (c : Curve) (b : Curve) : Prop where
  slab : ∃ σ τ, Slab N C (hat Φ c) b σ τ ∧ ∀ r ∈ Ico 0 τ, (hat Φ c).run r ∈ Φ.b.near (-((if Boxed Φ.i Φ.b Φ.u then 6 else 8) * Φ.L))
  stays : Stays Φ (hat Φ c)
  ini : Ini K₂ b
  seen : up Φ Φ.b '' (b.trace \ N) ⊆ (if Φ.i then wal Φ y else (Φ.seen y).1.trace) ∪ N11_4Sqg.rayNear Φ
end

/-- What is given of a strand with its sets at the end `b`. -/
structure At {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve) : Prop where
  geo : N11_4Sdj.Geo Φ
  based : Based Φ.p Φ.L A Φ.b Φ.J₁
  ok : Φ.OK (80 * Φ.L)
  nest : Nest Φ.J₁ Φ.s (Twin Φ.i Φ.b Φ.u) (Boxed Φ.i Φ.b Φ.u) N C K₁ K₂

/-- **B2. The middle**: its piece is read from the key, and it is a function of the record. -/
def ReadXStep : Prop := (∀ J : Junction, J.OK → Measurable (rdX J)) ∧ ∀ {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve), At Φ N C K₁ K₂ →
  (∀ x ∈ Φ.mids false, ReadX Φ N C K₁ x) ∧ ∀ x ∈ Φ.mids false, ∀ x' ∈ Φ.mids false, Φ.C.middle Φ.L Φ.D false x = Φ.C.middle Φ.L Φ.D false x' →
    rdX Φ.J₁ (nk Φ x) = rdX Φ.J₁ (nk Φ x')

/-- The key of the flank gives this piece. -/
def pcY {A : Scheme} (Φ : Strand A) (x y : Curve) : Curve := rdY Φ.J₁ Φ.s (Twin Φ.i Φ.b Φ.u) (Boxed Φ.i Φ.b Φ.u) (nk Φ (flk Φ x y Φ.s))

/-- **B3. The flank.** -/
def ReadYStep : Prop := (∀ (J : Junction) (s : Side) (tw bx : Prop), J.OK → (tw → J.e.wallValue (J.p.wall s) ≠ 0) → Measurable (rdY J s tw bx)) ∧
  ∀ {A : Scheme} (Φ : Strand A) (N C : Set Sph) (K₁ K₂ : Set Curve), At Φ N C K₁ K₂ → (∀ x y, N11_4Sdj.Before Φ y → ReadY Φ N C K₂ y (flk Φ x y Φ.s) (pcY Φ x y)) ∧
    ∀ x x' y y', N11_4Sdj.Before Φ y → N11_4Sdj.Before Φ y' → (Φ.seen y).1 = (Φ.seen y').1 → pcY Φ x y = pcY Φ x' y'

/-- **B4. The line of the chart**: off the path, each point of the two banks between the domain and the end `b` is one point of the line, in order. -/
def LineStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph) (a b : Curve) (σ τ σ' τ' : ℝ),
  Rdy Φ N₀ B₀ z → Pair N C → Slab N C (hat Φ z.x) a σ τ → Slab N C (hat Φ (flk Φ z.x z.y Φ.s)) b σ' τ' → z.P.trace ⊆ up Φ Φ.b '' C →
    (∀ r ∈ Ico 0 τ', up Φ Φ.b ((hat Φ (flk Φ z.x z.y Φ.s)).run r) ∉ z.P.trace) → Order Φ z 2 N C a b

end IGBlueprint.Lib.N11_4Sqm
