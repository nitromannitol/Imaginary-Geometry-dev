import IGBlueprint.Lib.N11_4ScwPar
import IGBlueprint.Lib.N11_4BorelChart

/-! # Node 11.4, the middle of a walk: the three gates (`GateStep`), cut into parts

One text for all three gates and for both kinds of ends. Everything is read in the coordinates of the shields at the end of the gate; `up` leads back.

**The idea.** At each end there are two fixed disjoint closed sets, chosen from the labels before the copy: `N` holds what the records do not see (the ends of the
middle and of the flank, the walk before its box), `C` holds all strokes and all levels beyond `6L`. Each of the two banks gives an ARC `a`, `b` from `N` to `C`,
a function of the record. A gate is a conformal rectangle in the half plane off `N`, `C`, `a`, `b` with its rails on a strand of `a` and a strand of `b` from `N` to `C`.
So it is off the strokes and the marks, it depends on the record only, and its constants come from `N`, `C` and from compact families of arcs.

An arc may come back to `N` or `C`, and a turn of `a` which nearly touches `C` leaves no room beside it. So a gate is made for a slightly larger pair `N'`, `C'`, one
of finitely many (`CoverStep`), and `Face` is asked for every larger pair.

* No labels, no chord: `ChartStep`, `CoverStep`, `RoomStep`, `PickStep`; they give `RefStep` (`N11_4SqgRef`).
* The labels: `SetStepA` (gates 0 and 1), `SetStepB` (gate 2).
* One chord, no labels: `CrossStep`, `FitStep`, `ApartStep`, `SealStep`.
`N11_4SqgRoot` proves `GateStep Adm i k p` from them. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

/-! ## Two sets and two arcs -/

/-- Two disjoint connected sets which both reach the line; between them only a bounded range of levels. -/
structure Pair (N C : Set Sph) : Prop where
  nClosed : IsClosed N
  cClosed : IsClosed C
  nConn : IsPreconnected N
  cConn : IsPreconnected C
  nLoc : SphereRiemann.LocConn N
  cLoc : SphereRiemann.LocConn C
  nSub : N ⊆ closure half
  cSub : C ⊆ closure half
  disj : Disjoint N C
  nLine : ∃ p ∈ N, p ∉ half
  cLine : ∃ p ∈ C, p ∉ half

/-- Off the two sets the levels are bounded. -/
def Lies (N C : Set Sph) (R : ℝ) : Prop := ∀ p ∈ closure half, p ∉ N ∪ C → |level p| ≤ R

/-- `(s₀, s₁)` is a strand of `a` from `N` to `C`: between its ends it is off both. -/
structure Str (N C : Set Sph) (a : Curve) (s₀ s₁ : ℝ) : Prop where
  lo : 0 ≤ s₀
  lt : s₀ < s₁
  hi : s₁ ≤ 1
  inN : a.run s₀ ∈ N
  inC : a.run s₁ ∈ C
  off : ∀ r ∈ Ioo s₀ s₁, a.run r ∉ N ∪ C

/-- The turns of `a` which begin and end in `N` and do not come to `C`. -/
def turns (N C : Set Sph) (a : Curve) : Set Sph :=
  {p | ∃ r s t : ℝ, 0 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ a.run s = p ∧ a.run r ∈ N ∧ a.run t ∈ N ∧ ∀ u ∈ Icc r t, a.run u ∉ C}

/-- An arc from `N` to `C`. -/
structure Arc (N C : Set Sph) (a : Curve) : Prop where
  simple : a.Simple
  sub : a.trace ⊆ closure half
  start : a.start ∈ N
  finish : a.finish ∈ C

/-- What is cut out of the sphere. -/
def cutOf (N C : Set Sph) (a b : Curve) : Set Sph := halfᶜ ∪ N ∪ C ∪ a.trace ∪ b.trace

/-- **A strand of `a` and a strand of `b` lie on one face of the picture**, `a` to the left: along the line of a chart of the face `a` runs towards `N`,
and `b` runs away from `N`. (Which strands these are is not said: a bank may come to `C` and go back to `N` first. The side matters: without it the face could
lie behind the banks.) -/
structure Face (N C : Set Sph) (a b : Curve) : Prop where
  arc₁ : Arc N C a
  arc₂ : Arc N C b
  meet : a.trace ∩ b.trace ⊆ C
  join : ∃ O, IsComp (cutOf N C a b)ᶜ O ∧ ∃ (f : SphereMap) (s₀ s₁ t₀ t₁ u v u' v' : ℝ) (α β : ℝ → ℝ), Extended f half O ∧
    Str N C a s₀ s₁ ∧ Str N C b t₀ t₁ ∧ u < v ∧ u' < v' ∧
    StrictAntiOn α (Ioo u v) ∧ MapsTo α (Ioo u v) (Ioo s₀ s₁) ∧ (∀ r ∈ Ioo u v, f (realPt r) = a.run (α r)) ∧
    StrictMonoOn β (Ioo u' v') ∧ MapsTo β (Ioo u' v') (Ioo t₀ t₁) ∧ ∀ r ∈ Ioo u' v', f (realPt r) = b.run (β r)

/-- The same for every larger pair. -/
def Faces (N C : Set Sph) (a b : Curve) : Prop := ∀ N' C', Pair N' C' → N ⊆ N' → C ⊆ C' → Face N' C' a b

/-- The rails of `g`: the lower one on a strand of `a`, the upper one on a strand of `b`, both running towards `N`. -/
def Rails (N C : Set Sph) (a b : Curve) (g : ℂ → Sph) : Prop :=
  ∃ s₀ s₁ t₀ t₁ : ℝ, Str N C a s₀ s₁ ∧ Str N C b t₀ t₁ ∧ ∃ α β : ℝ → ℝ,
    StrictAntiOn α (Icc (-4) 4) ∧ MapsTo α (Icc (-4) 4) (Ioo s₀ s₁) ∧ (∀ t ∈ Icc (-4 : ℝ) 4, g ⟨t, 0⟩ = a.run (α t)) ∧
    StrictAntiOn β (Icc (-4) 4) ∧ MapsTo β (Icc (-4) 4) (Ioo t₀ t₁) ∧ ∀ t ∈ Icc (-4 : ℝ) 4, g ⟨t, 1⟩ = b.run (β t)

/-- A gate between the two arcs for the pair `N`, `C`; `a` is the lower rail. -/
structure Good (N C : Set Sph) (a b : Curve) (δ : ℝ) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g long
  inj : InjOn g long
  inside : ∀ p ∈ long, p.im ∈ Ioo 0 1 → g p ∈ (cutOf N C a b)ᶜ
  rails : Rails N C a b g
  conf : ∃ e ∈ Icc (min δ 1) 1, DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) {z : ℂ | |z.re| < 4 * e ∧ z.im ∈ Ioo 0 1} ∧
    δ ≤ ‖deriv (value ∘ g ∘ N11_4.stretch e) rCenter‖ / ‖(value ∘ g ∘ N11_4.stretch e) rCenter‖

/-- **A gate between the two arcs**, for some larger pair. -/
def RefGate (N C : Set Sph) (a b : Curve) (δ : ℝ) (g : ℂ → Sph) : Prop :=
  ∃ N' C', Pair N' C' ∧ N ⊆ N' ∧ C ⊆ C' ∧ Good N' C' a b δ g

/-- What is fixed before the copy: the pair, and compact families for the two arcs. -/
structure Setup (N C : Set Sph) (K₁ K₂ : Set Curve) : Prop where
  pair : Pair N C
  lies : ∃ R, Lies N C R
  comp₁ : compactCurves K₁
  comp₂ : compactCurves K₂
  mem₁ : ∀ c ∈ K₁, c.Simple ∧ c.trace ⊆ closure half
  mem₂ : ∀ c ∈ K₂, c.Simple ∧ c.trace ⊆ closure half
  meet : ∀ c ∈ K₁, ∀ c' ∈ K₂, c.trace ∩ c'.trace ⊆ C

/-- `a` is an initial part of a member of `K`. -/
def Ini (K : Set Curve) (a : Curve) : Prop := ∃ c ∈ K, a.Prefix c

/-- **The gates of a compact family of arcs**: one `δ`, and the gate is a Borel function of the two arcs. Where there is no face it is a point of the line. -/
def RefStep : Prop := ∀ (N C : Set Sph) (K₁ K₂ : Set Curve), Setup N C K₁ K₂ → ∃ (δ : ℝ) (g : Curve × Curve → ℂ → Sph), 0 < δ ∧
  (Measurable fun p : (Curve × Curve) × ℂ => g p.1 p.2) ∧ (∀ a b, RefGate N C a b δ (g (a, b)) ∨ ∀ p, g (a, b) p = pt 0) ∧
  ∀ a b, Ini K₁ a → Ini K₂ b → Faces N C a b → RefGate N C a b δ (g (a, b))

/-! ## The parts of `RefStep` -/

/-- The chart `f` of a face with its four corners: over `[q₁, q₂]` lies `N` with its turns, beyond `p₁`, `p₂` lies `C` with its turns, between them a strand of `a` on the left and one of `b` on the right. -/
structure Quad (N C : Set Sph) (a b : Curve) (f : SphereMap) (p₁ q₁ q₂ p₂ : ℝ) : Prop where
  lt₁ : p₁ < q₁
  le : q₁ ≤ q₂
  lt₂ : q₂ < p₂
  inner : ∀ r ∈ Icc q₁ q₂, f (realPt r) ∈ N ∪ turns N C a ∪ turns N C b
  outer : ∀ r : ℝ, r ≤ p₁ ∨ p₂ ≤ r → f (realPt r) ∈ C ∪ turns C N a ∪ turns C N b
  far : f pole ∈ C ∪ turns C N a ∪ turns C N b
  left : ∃ s₀ s₁, Str N C a s₀ s₁ ∧ ∃ α : ℝ → ℝ, StrictAntiOn α (Ioo p₁ q₁) ∧ MapsTo α (Ioo p₁ q₁) (Ioo s₀ s₁) ∧
    ∀ r ∈ Ioo p₁ q₁, f (realPt r) = a.run (α r)
  right : ∃ t₀ t₁, Str N C b t₀ t₁ ∧ ∃ β : ℝ → ℝ, StrictMonoOn β (Ioo q₂ p₂) ∧ MapsTo β (Ioo q₂ p₂) (Ioo t₀ t₁) ∧
    ∀ r ∈ Ioo q₂ p₂, f (realPt r) = b.run (β r)

/-- Two strands do not come to the same point of `C` (else `C` could be a single point of the boundary of the face). -/
def Split (N C : Set Sph) (a b : Curve) : Prop := ∀ s₀ s₁ t₀ t₁, Str N C a s₀ s₁ → Str N C b t₀ t₁ → a.run s₁ ≠ b.run t₁

/-- **R1. The chart of a face.** Plane topology: two disjoint connected sets off a simply connected region are not linked on its boundary. -/
def ChartStep : Prop := ∀ (N C : Set Sph) (a b : Curve), Pair N C → Face N C a b → Split N C a b → ∃ O, IsComp (cutOf N C a b)ᶜ O ∧
  ∃ (f : SphereMap) (p₁ q₁ q₂ p₂ : ℝ), Extended f half O ∧ Quad N C a b f p₁ q₁ q₂ p₂

/-- The two arcs keep apart from `N` and `C` and from one another, uniformly: `S`, `T` and `σ` do not depend on them. -/
structure Tame (N C S T : Set Sph) (σ : ℝ) (a b : Curve) : Prop where
  inS : N ∪ turns N C a ∪ turns N C b ⊆ S
  inT : C ∪ turns C N a ∪ turns C N b ⊆ T
  sep : ∀ p ∈ a.trace, ∀ q ∈ b.trace, p ∉ T → q ∉ T → σ ≤ sdist p q
  ends : Split N C a b

/-- **R2. Finitely many larger pairs** serve all arcs. Compactness only. -/
def CoverStep : Prop := ∀ (N C : Set Sph) (K₁ K₂ : Set Curve), Setup N C K₁ K₂ → ∃ (n : ℕ) (N' C' S T : Fin n → Set Sph) (σ : ℝ), 0 < σ ∧
  (∀ i, Pair (N' i) (C' i) ∧ N ⊆ N' i ∧ C ⊆ C' i ∧ IsClosed (S i) ∧ IsClosed (T i) ∧ Disjoint (S i) (T i)) ∧
  ∀ a b, Ini K₁ a → Ini K₂ b → Arc N C a → Arc N C b → ∃ i, Tame (N' i) (C' i) (S i) (T i) σ a b

/-- **R3. Room for a gate**: a countable family of gates of the half plane, chosen before the arcs, one of which is good in every chart of the face.
Conformal estimates only (`N11_4Rga.uniform`, `N11_4Awg.scale`, `N11_4Awg.thin`). -/
def RoomStep : Prop := ∀ (S T : Set Sph) (σ R : ℝ), IsClosed S → IsClosed T → Disjoint S T → 0 < σ → ∃ (δ : ℝ) (γ : ℕ → Gate), 0 < δ ∧
  (∀ m, ContinuousOn (γ m) long ∧ MapsTo (γ m) long (closure half)) ∧
  ∀ (N C : Set Sph) (a b : Curve), Pair N C → Lies N C R → Face N C a b → Tame N C S T σ a b → ∀ O, IsComp (cutOf N C a b)ᶜ O →
    (∃ (f : SphereMap) (p₁ q₁ q₂ p₂ : ℝ), Extended f half O ∧ Quad N C a b f p₁ q₁ q₂ p₂) →
      ∀ f, Extended f half O → ∃ m, Good N C a b δ (f ∘ γ m)

/-- **R4. The Borel choice** of the pair, the face and the gate. Measurability only (`N11_4BorelChart`, base points in a countable dense set). -/
def PickStep : Prop := ∀ (N C : Set Sph) (K₁ K₂ : Set Curve), Setup N C K₁ K₂ → ∀ (n : ℕ) (N' C' : Fin n → Set Sph),
  (∀ i, Pair (N' i) (C' i) ∧ N ⊆ N' i ∧ C ⊆ C' i) → ∀ (δ : ℝ) (γ : Fin n → ℕ → Gate), 0 < δ →
    (∀ i m, ContinuousOn (γ i m) long ∧ MapsTo (γ i m) long (closure half)) → ∃ g : Curve × Curve → ℂ → Sph,
      (Measurable fun p : (Curve × Curve) × ℂ => g p.1 p.2) ∧ (∀ a b, RefGate N C a b δ (g (a, b)) ∨ ∀ p, g (a, b) p = pt 0) ∧
      ∀ a b, Ini K₁ a → Ini K₂ b → Faces N C a b → (∃ i O, IsComp (cutOf (N' i) (C' i) a b)ᶜ O ∧ (∃ f, Extended f half O) ∧
        ∀ f, Extended f half O → ∃ m, Good (N' i) (C' i) a b δ (f ∘ γ i m)) → RefGate N C a b δ (g (a, b))

/-! ## The sets and the arcs at a state -/

variable {A : Scheme}

/-- From the coordinates of the shields at the end `e` to the picture. -/
def up (Φ : Strand A) (e : End) : SphereMap := dilation (Real.exp (e.sign * Φ.h e))

/-- The side of the chart on which the arc `a` of the gate `j` lies. For `j = 0, 1` both arcs lie there, for `j = 2` the arc `b` lies on the other side. -/
def sideOf (Φ : Strand A) (j : Fin 3) : Side := if j = 0 then (departSide Φ.a Φ.s.opp).opp else departSide Φ.a Φ.s.opp

/-- From the time `s₀` on the arc `a` is seen on the ray `t` of the chart; with `out` it runs away from `0`. -/
structure Lift (Φ : Strand A) (z : Pt) (e : End) (a : Curve) (t : Side) (out : Bool) (s₀ : ℝ) (ρ : ℝ → ℝ) : Prop where
  mem : s₀ ∈ Ico (0 : ℝ) 1
  cont : ContinuousOn ρ (Icc s₀ 1)
  ray : ∀ s ∈ Icc s₀ 1, 0 ≤ t.sign * ρ s
  mono : if out then StrictMonoOn (fun s => t.sign * ρ s) (Icc s₀ 1) else StrictAntiOn (fun s => t.sign * ρ s) (Icc s₀ 1)
  eq : ∀ s ∈ Icc s₀ 1, z.d.f (realPt (ρ s)) = up Φ e (a.run s)

/-- The order on the line of the chart: between the two arcs lies `N`. Off them the two far ends of the arcs, the launch point and, for the first two gates,
the goal are joined over `C`. -/
def Order (Φ : Strand A) (z : Pt) (j : Fin 3) (N C : Set Sph) (a b : Curve) : Prop :=
  let t := sideOf Φ j
  let e := gEnd Φ j
  ∃ (s₁ s₂ : ℝ) (ρ₁ ρ₂ : ℝ → ℝ), a.run s₁ ∈ N ∧ b.run s₂ ∈ N ∧
    (if j = 2 then Lift Φ z e a t false s₁ ρ₁ ∧ Lift Φ z e b t.opp false s₂ ρ₂ ∧
        (∀ r : ℝ, t.sign * ρ₁ s₁ ≤ t.sign * r → z.d.f (realPt r) ∈ up Φ e '' N) ∧ ∀ r : ℝ, t.opp.sign * ρ₂ s₂ ≤ t.opp.sign * r → z.d.f (realPt r) ∈ up Φ e '' N
      else Lift Φ z e a t true s₁ ρ₁ ∧ Lift Φ z e b t false s₂ ρ₂ ∧ t.sign * ρ₂ s₂ ≤ t.sign * ρ₁ s₁ ∧
        ∀ r : ℝ, t.sign * ρ₂ s₂ ≤ t.sign * r → t.sign * r ≤ t.sign * ρ₁ s₁ → z.d.f (realPt r) ∈ up Φ e '' N) ∧
    ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧ z.d.f '' D ⊆ up Φ e '' C ∧ pt 0 ∈ D ∧ realPt (ρ₁ 1) ∈ D ∧ realPt (ρ₂ 1) ∈ D ∧ (j ≠ 2 → pole ∈ D)

/-- The wall in the windows of the boxed ends (`N11_4SqmTxt`): there the first walk runs along the ray, which is known although its record begins at the
level `0` only; and a stroke may touch the wall up to the level `5L`, so the gate `0` lies beyond. -/
def rayNear (Φ : Strand A) : Set Sph :=
  {q | q ∈ closure Φ.s.physicalRay ∧ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∨ Boxed Φ.i Φ.b Φ.u ∧ q ∈ wnd Φ Φ.b)}

/-- The curves on which the point `q` lies are seen there by the records (the words of `Recs` in `N11_4ScwPar`, with `rayNear`; at a boxed end a point where the
path touches the flank may be known from the path only). -/
structure Known (Φ : Strand A) (z : Pt) (q : Sph) : Prop where
  x : q ∈ z.x.trace → q ∈ (Φ.C.middle Φ.L Φ.D false z.x).trace
  p : q ∈ z.P.trace → q ∈ z.u.1.trace ∪ z.m.trace
  w : q ∈ wal Φ z.y → q ∈ (if Φ.i then wal Φ z.y else (Φ.seen z.y).1.trace) ∪ rayNear Φ ∨ (Boxed Φ.i Φ.a Φ.u ∧ q ∈ wnd Φ Φ.a ∧ q ∈ z.P.trace)

/-- **The sets `N`, `C` and the arcs `a`, `b` at the state `z` for the gate `j`.** No labels are left here. -/
structure Site (Φ : Strand A) (H : ℝ) (z : Pt) (j : Fin 3) (N C : Set Sph) (a b : Curve) : Prop where
  pair : Pair N C
  arc₁ : Arc N C a
  arc₂ : Arc N C b
  meet : a.trace ∩ b.trace ⊆ C
  rail₁ : up Φ (gEnd Φ j) '' (a.trace \ (N ∪ C)) ⊆ bk₁ Φ j z
  rail₂ : up Φ (gEnd Φ j) '' (b.trace \ (N ∪ C)) ⊆ bk₂ Φ j z
  /-- the banks are covered; for the gate `0` nothing is said of the middle -/
  cover : half ∩ ((if j = 0 then ∅ else z.x.trace) ∪ wal Φ z.y ∪ z.P.trace) ⊆ up Φ (gEnd Φ j) '' (N ∪ C ∪ a.trace ∪ b.trace)
  launch : z.d.launch ∈ up Φ (gEnd Φ j) '' C
  goal : z.d.goal ∈ up Φ (gEnd Φ j) '' (if j = 2 then N else C)
  marks : ∀ v ∈ z.d.w.marks, z.d.f (realPt v) ∉ up Φ (gEnd Φ j) '' ((a.trace ∪ b.trace) \ (N ∪ C))
  strokes : ∀ σ, StrokeOr Φ z σ → σ.trace ⊆ up Φ (gEnd Φ j) '' C
  near : ∀ p ∈ closure half, p ∉ up Φ (gEnd Φ j) '' (N ∪ C) → |level p - (gEnd Φ j).sign * Φ.h (gEnd Φ j)| ≤ H ∧ p ∈ wnd Φ (gEnd Φ j)
  wide : ∀ p ∈ closure half, p ∉ (gEnd Φ j).near (Φ.h (gEnd Φ j) - 6 * Φ.L) → p ∈ up Φ (gEnd Φ j) '' C
  /-- off `N` and `C` the arcs lie on the parts which the records see -/
  recs : z.μ ≠ .idle → ∀ q ∈ up Φ (gEnd Φ j) '' ((a.trace ∪ b.trace) \ (N ∪ C)), Known Φ z q
  order : Order Φ z j N C a b

/-- After the first stroke from a box: the path closes off the flank `a` near the box. -/
structure Held (Φ : Strand A) (z : Pt) (N C : Set Sph) (a b : Curve) : Prop where
  path : z.P.trace ⊆ up Φ Φ.a '' (N ∪ C ∪ b.trace)
  line : up Φ Φ.a '' a.trace ⊆ wal Φ z.y ∩ closure Φ.s.physicalRay
  launch : z.d.launch ∈ up Φ Φ.a '' C
  near : ∀ p ∈ closure half, p ∉ up Φ Φ.a '' (N ∪ C) → p ∈ wnd Φ Φ.a
  /-- the path so far has not come to the other end -/
  goal : z.d.goal ∉ z.P.trace

/-! ## The labels -/

/-- **S1. The sets and the arcs at the first end**, for the gates `0` and `1` (the arcs after the copy, since the crossing in the key is not moved); at an end without a box the gate `0` does not occur. -/
def SetStepA (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N C : Set Sph) (K₁ K₂ : Fin 3 → Set Curve) (H Dm : ℝ),
      (∀ j, j ≠ 2 → Setup N C (K₁ j) (K₂ j)) ∧ ∀ (Cp : Copy A) (D D₀ D₁ : ℝ),
        let Φ : Strand A := ⟨k, p, L, i, s, Cp, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∃ F G : Fin 3 → Key × Key → Curve, (∀ j, Measurable (F j) ∧ Measurable (G j)) ∧
          (∀ z, Rdy Φ N₀ B₀ z → ∀ j, j ≠ 2 → Act j z →
            Ini (K₁ j) (F j (key Φ z)) ∧ Ini (K₂ j) (G j (key Φ z)) ∧ Site Φ H z j N C (F j (key Φ z)) (G j (key Φ z))) ∧
          (∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → ∀ j, j ≠ 2 → Act j z → Act j z' →
            F j (key Φ z) = F j (key Φ z') ∧ G j (key Φ z) = G j (key Φ z')) ∧
          ∀ z, Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u →
            Held Φ z N C (F 0 (key Φ z)) (G 0 (key Φ z)) ∧ z.u.1.finish ∈ wnd Φ Φ.a

/-- **S2. The same at the other end**, for the gate `2`. -/
def SetStepB (Adm : Profile → ℝ → Scheme → Prop) (i : Bool) (k : ℝ) (p : Profile) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ A : Scheme, Adm p L A → ∀ J₀ J₁ : Junction, Based p L A (endA i) J₀ → Based p L A (endB i) J₁ → ∀ s : Side,
    ∀ (N₀ : ℕ) (B₀ : ℝ), ∃ (N C : Set Sph) (K₁ K₂ : Set Curve) (H Dm : ℝ),
      Setup N C K₁ K₂ ∧ ∀ (Cp : Copy A) (D D₀ D₁ : ℝ),
        let Φ : Strand A := ⟨k, p, L, i, s, Cp, D, J₀, J₁, D₀, D₁⟩
        Φ.OK Dm → ∃ F G : Key × Key → Curve, Measurable F ∧ Measurable G ∧ (∀ z, Rdy Φ N₀ B₀ z → Ini K₁ (F (key Φ z)) ∧ Ini K₂ (G (key Φ z)) ∧ Site Φ H z 2 N C (F (key Φ z)) (G (key Φ z))) ∧
          ∀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → F (key Φ z) = F (key Φ z') ∧ G (key Φ z) = G (key Φ z')

/-! ## One chord -/

/-- Whether the first bank is the lower rail, that is, lies to the left. -/
def orient (Φ : Strand A) (j : Fin 3) : Bool := decide (if j = 2 then sideOf Φ j = .right else sideOf Φ j = .left)

/-- The two arcs with the left one first. -/
def lft (o : Bool) (a b : Curve) : Curve := if o then a else b
def rgt (o : Bool) (a b : Curve) : Curve := if o then b else a

/-- **T1. The two strands lie on one face**: a crosscut close to the part of `N` which joins the two arcs (Zoretti), in the chart of the state. -/
def CrossStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ H : ℝ) (z : Pt) (j : Fin 3) (N C : Set Sph) (a b : Curve),
  Rdy Φ N₀ B₀ z → Act j z → Site Φ H z j N C a b → Faces N C (lft (orient Φ j) a b) (rgt (orient Φ j) a b)

/-- **T2. A gate between the arcs is a gate of the state.** -/
def FitStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ H δ : ℝ) (z : Pt) (j : Fin 3) (N C : Set Sph) (a b : Curve) (g : ℂ → Sph),
  Rdy Φ N₀ B₀ z → Act j z → Site Φ H z j N C a b → z.d.goal ∉ z.P.trace → 0 < δ →
    RefGate N C (lft (orient Φ j) a b) (rgt (orient Φ j) a b) δ g → Fit Φ δ H z j (up Φ (gEnd Φ j) ∘ g) ∧
    (∀ p ∈ long, p.im = (if orient Φ j then 0 else 1) → up Φ (gEnd Φ j) (g p) ∈ bk₁ Φ j z) ∧
    ∀ p ∈ long, p.im = (if orient Φ j then 1 else 0) → up Φ (gEnd Φ j) (g p) ∈ bk₂ Φ j z

/-- **T0. Two windows without common points**: the gates `0` and `1` both have a rail on the crossing, so they get different larger pairs. -/
def WindowStep : Prop := ∀ N C : Set Sph, Pair N C → ∃ N₀ C₀ N₁ C₁ : Set Sph, Pair N₀ C₀ ∧ Pair N₁ C₁ ∧ N ⊆ N₀ ∧ C ⊆ C₀ ∧ N ⊆ N₁ ∧ C ⊆ C₁ ∧
  closure half \ (N₀ ∪ C₀) ⊆ N₁ ∪ C₁

/-- **T3. Two gates lie apart**: at one end in windows without common points, or at the two ends, where each window lies in the far set of the other. -/
def ApartStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ H H' δ : ℝ) (z : Pt) (j j' : Fin 3) (N C N' C' : Set Sph) (a b a' b' : Curve)
  (g g' : ℂ → Sph), Rdy Φ N₀ B₀ z → Act j z → Act j' z → j < j' → Site Φ H z j N C a b → Site Φ H' z j' N' C' a' b' → 0 < δ →
    RefGate N C (lft (orient Φ j) a b) (rgt (orient Φ j) a b) δ g → RefGate N' C' (lft (orient Φ j') a' b') (rgt (orient Φ j') a' b') δ g' →
    Fit Φ δ H z j (up Φ (gEnd Φ j) ∘ g) → Fit Φ δ H' z j' (up Φ (gEnd Φ j') ∘ g') →
    (j' = 2 ∧ closure half \ up Φ Φ.a '' (N ∪ C) ⊆ up Φ Φ.b '' C' ∧ closure half \ up Φ Φ.b '' (N' ∪ C') ⊆ up Φ Φ.a '' C ∨ j' = 1 ∧ closure half \ (N ∪ C) ⊆ N' ∪ C') →
      Apart z.d (up Φ (gEnd Φ j) ∘ g) (up Φ (gEnd Φ j') ∘ g')

/-- **T4. After the first stroke the gate `0` lies off the domain.** -/
def SealStep : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ δ : ℝ) (z : Pt) (N C : Set Sph) (a b : Curve) (g : ℂ → Sph),
  Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → Pair N C → Held Φ z N C a b → RefGate N C (lft (orient Φ 0) a b) (rgt (orient Φ 0) a b) δ g →
    Disjoint z.d.region (up Φ Φ.a ∘ g '' long)

end IGBlueprint.Lib.N11_4Sqg
