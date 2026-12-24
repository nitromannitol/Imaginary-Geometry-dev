import IGBlueprint.Lib.N11_4TrimRoot
import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4FarArc

/-! # Node 11.4, the middle comparison: the third gate and the cores, corrected text

TEXT CHANGE. `TrimFarGate κ : TrimFirstGates κ → TrimFrames κ` (`N11_4TrimRoot`) cannot be used as typed. The frames compare the two chords along the
whole corridor, but `TrimFirstAt` describes the alternative chord only at the two gates: it does not say that the two domains agree away from the
other end, nor what the alternative chord reads between the gates, nor where it aims, nor that the first gates keep away from the other end.
`FirstAtF` is `TrimFirstAt` with these clauses, and `FirstGatesF κ` is `TrimFirstGates κ` with `FirstAtF`; nothing else is changed, but that `FirstGatesF` asks the room clause `LabelRoom` of the two junctions
(`N11_4LabelRoom`): without it the statement is false.  It also asks that the box of the first junction has a crossing which goes far (`FarArc`,
`N11_4FarArc`), which it has wherever there is an `Arc`.

`hull J κ D`: what lies behind the cuts at the end `J`: for a flank with a label all ways from its gate `v` through its tube to the end, for a flank along
the wall the wall from the cut on, and the levels near the end. The alternative chord may be completed there as one likes.

The rest is cut into five statements, independent of each other: `FarGateStep` (the third gate, in the picture), `LiftStep` (a Borel lift of a gate),
`CoreStep` (a Borel core of three gates), `RailStep` (the third gate in the alternative chart), `FrameStep` (the frame of one chord). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-! ## The sets at the other end -/

/-- The ways from the gate `v` of a label through its tube to the end, on the exterior side of the box. The early part of a flank which uses the
label is one of them. -/
def Way (X : ArcLabel) (e : End) (r : Curve) : Prop :=
  r.trace ⊆ closure half ∧ r.start ∈ X.B.v ∧ r.finish = e.turn (pt 0) ∧ X.broad.follows r ∧ X.B.exterior r.rev

/-- What lies behind the cut of the flank on the side `t`. -/
def behind (J : Junction) (κ : Shape) (t : Side) (D : ℝ) : Set Sph :=
  match J.flank κ t with
  | some P => dilation (Real.exp (J.e.sign * (D + P.off))) ''
      (P.X.B.F '' {z ∈ EndBox.frame | z.re = 0 ∧ |z.im| ≤ 1} ∪ closure (⋃ r ∈ {r | Way P.X J.e r}, r.trace))
  | none => closure t.physicalRay ∩ closure (J.e.near (J.deep D))

/-- What lies behind the cuts. -/
def hull (J : Junction) (κ : Shape) (D : ℝ) : Set Sph := closure (J.e.near (D + 8 * J.L)) ∪ ⋃ t, behind J κ t D

/-- The levels at the end which the first gates do not reach. -/
def window (J : Junction) (D : ℝ) : Set Sph := J.e.near (D - 12 * J.L)

/-! ## The first gates, corrected -/

/-- Two gates and a third one. -/
def trio {α : Type*} (g : Fin 2 → α) (a : α) : Fin 3 → α := ![g 0, g 1, a]

variable (J₀ J₁ : Junction) (κ : Shape)

/-- The cut of the first two gates and the hull. -/
def firstCut (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Set Sph :=
  (⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) ∪ hull J₁ κ x.D₁

/-- The point from which the common part is seen. -/
def basePt (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Sph := phys (x.key J₀ J₁ κ) 0 ⟨-2, 1/2⟩

/-- The part of the chord's domain which is seen from the first gates off the hull. -/
def firstPart (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Set Sph :=
  connectedComponentIn (x.d.region \ firstCut J₀ J₁ κ phys x) (basePt J₀ J₁ κ phys x)

/-- **`TrimFirstAt` with the missing clauses.** -/
structure FirstAtF (alt : (ℝ × ℝ) × Key → ChordData) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate) (x : MidChord) (N : ℕ) (B : ℝ) : Prop
    extends TrimFirstAt J₀ J₁ κ alt phys g₀ g₁ x N B where
  /-- the first gates keep away from the other end -/
  away : ∀ i, Disjoint (phys (x.key J₀ J₁ κ) i '' withRails) (window J₁ x.D₁)
  /-- off the hull the two domains are the same, as seen from the first gates -/
  same : connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ firstCut J₀ J₁ κ phys x) (basePt J₀ J₁ κ phys x) = firstPart J₀ J₁ κ phys x
  /-- both chords start at the tip, on the near side of the gates, and see it only once -/
  start₁ : (alt (trim J₀ J₁ κ x)).launch = x.d.launch
  tip₀ : ∀ u ∈ closure half, x.d.f u = x.d.launch → u = pt 0
  tip₁ : ∀ u ∈ closure half, (alt (trim J₀ J₁ κ x)).f u = x.d.launch → u = pt 0
  near₀ : ∀ᶠ w in 𝓝[half] (pt 0), x.d.f w ∈ firstPart J₀ J₁ κ phys x
  near₁ : ∀ᶠ w in 𝓝[half] (pt 0), (alt (trim J₀ J₁ κ x)).f w ∈ firstPart J₀ J₁ κ phys x
  /-- both chords aim at the end, on the near side of the first two gates -/
  goal₁ : (alt (trim J₀ J₁ κ x)).goal = J₁.e.turn (pt 0)
  far₀ : ∀ᶠ w in 𝓝[half] pole, x.d.f w ∈
    connectedComponentIn (x.d.region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x)
  far₁ : ∀ᶠ w in 𝓝[half] pole, (alt (trim J₀ J₁ κ x)).f w ∈
    connectedComponentIn ((alt (trim J₀ J₁ κ x)).region \ ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x)
  /-- an access from the common part, off the hull, is read alike -/
  reads : ∀ (l : Filter Sph) [NeBot l], l ≤ 𝓟 (firstPart J₀ J₁ κ phys x) → ∀ u ∈ closure half \ half, ∀ v ∈ closure half \ half,
    ∀ p ∉ hull J₁ κ x.D₁, Tendsto id l (𝓝 p) → Tendsto (InverseOn x.d.f half) l (𝓝 u) →
      Tendsto (InverseOn (alt (trim J₀ J₁ κ x)).f half) l (𝓝 v) → x.d.sameReading (alt (trim J₀ J₁ κ x)) u v
  /-- no listed mark of the alternative chord in the window, but the start -/
  clean : ∀ u ∈ (alt (trim J₀ J₁ κ x)).w.marks, u ≠ 0 → (alt (trim J₀ J₁ κ x)).f (realPt u) ∉ window J₁ x.D₁

/-- **`TrimFirstGates` with `FirstAtF`.** The other words are those of `TrimFirstGates`. -/
def FirstGatesF (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ → J₁.LabelRoom κ → J₀.FarArc κ →
  ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∃ (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate)
    (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate),
    Measurable alt ∧ Measurable (fun p : ((ℝ × ℝ) × Key) × Sph => (alt p.1).f p.2) ∧
    (∀ i, Measurable fun p : ((ℝ × ℝ) × Key) × ℂ => g₁ p.1 i p.2) ∧
    (∃ R : Set ((ℝ × ℝ) × Key), MeasurableSet R ∧
      (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → trim J₀ J₁ κ x ∈ R) ∧
      ∀ z ∈ R, ContinuousOn (alt z).f (closure half) ∧ InjOn (alt z).f half ∧
        ∀ i, ContinuousOn (g₁ z i) withRails) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, x.d.agrees y.d Z →
        (alt (trim J₀ J₁ κ x)).agrees (alt (trim J₀ J₁ κ y)) Z) ∧
    (∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ →
      HalfFlanks x → HalfFlanks y →
      x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ J ∈ ({J₀, J₁} : Set Junction), ∀ a : ℝ,
        (∀ s, OrderedMatch (J.e.near a) (x.c s) (y.c s)) →
        InOrder (alt (trim J₀ J₁ κ x)) (alt (trim J₀ J₁ κ y)) (J.e.near a)) ∧
    GateBounds phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ phys (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → FirstAtF J₀ J₁ κ alt phys g₀ g₁ x N B

/-! ## The third gate in the picture -/

/-- What is left of the half plane off the flanks and the third gate. -/
def offGate (x : MidChord) (G : ℂ → Sph) : Set Sph := half \ ((⋃ t, (x.c t).trace) ∪ G '' transverse)

/-- **The third gate at one chord**: it runs from flank to flank, on their trimmed parts, round the hull, and no arc meets it. The alternative chord does
not occur. -/
structure FarGate (x : MidChord) (G : ℂ → Sph) : Prop where
  cont : ContinuousOn G withRails
  inj : InjOn G withRails
  inside : G '' rect ⊆ half \ ⋃ t, (x.c t).trace
  rails : ∀ w ∈ withRails \ rect, ∃ t, G w ∈ ((trim J₀ J₁ κ x).2.1 t).trace
  level : G '' withRails ⊆ window J₁ x.D₁
  off : Disjoint (G '' withRails) (hull J₁ κ x.D₁)
  /-- the near side of the gate does not reach the hull -/
  closes : Disjoint (closure (connectedComponentIn (offGate x G) (G ⟨-2, 1/2⟩))) (hull J₁ κ x.D₁)
  /-- the far side of the gate stays in the window -/
  cap : connectedComponentIn (offGate x G) (G ⟨2, 1/2⟩) ⊆ window J₁ x.D₁
  /-- the gate lies between the flanks, where the box is -/
  seat : dilation (Real.exp (J₁.e.sign * x.height₁ J₁ κ)) '' (J₁.box κ).F.box.area ⊆
    connectedComponentIn ((half \ ⋃ t, (x.c t).trace) ∩ window J₁ x.D₁) (G ⟨-2, 1/2⟩)
  /-- the flanks beyond their cuts lie in the hull -/
  late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ hull J₁ κ x.D₁
  arcs : ∀ m, x.Arc J₀ J₁ κ m → Disjoint m.trace (G '' withRails)

/-- **(1) The third gate**, in the picture: a function of the key with uniform constants, and a Borel function of the trimmed record. It depends on the
trimmed flanks near the other end only. -/
def FarGateStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (pic : (ℝ × ℝ) × Key → ℂ → Sph),
    Measurable (fun p : ((ℝ × ℝ) × Key) × ℂ => pic p.1 p.2) ∧
    GateBounds (fun k (_ : Fin 1) => G k) (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    GateLevels J₀ J₁ (fun k (_ : Fin 1) => G k) (trimKeys J₀ J₁ κ r₀ r₁ ρ N₀ B₀) ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      EqOn (pic (trim J₀ J₁ κ x)) (G (x.key J₀ J₁ κ)) withRails ∧ FarGate J₀ J₁ κ x (G (x.key J₀ J₁ κ))

/-! ## Two Borel choices, without labels -/

/-- `g` is the gate `q`, read in the chart `f`. -/
structure Lifts (f : SphereMap) (q : ℂ → Sph) (g : Gate) : Prop where
  cont : ContinuousOn g withRails
  maps : MapsTo g rect half
  eq : EqOn (f ∘ g) q withRails

/-- **(2) The lift of a gate is a Borel function of chart and gate**, wherever there is one. In the open rectangle it is the inverse of the chart, on the
rails its limit. -/
def LiftStep : Prop := ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (f : Z → SphereMap) (q : Z → ℂ → Sph) (R : Set Z),
  Measurable (fun p : Z × Sph => f p.1 p.2) → Measurable (fun p : Z × ℂ => q p.1 p.2) → MeasurableSet R →
  (∀ z ∈ R, ContinuousOn (f z) (closure half) ∧ InjOn (f z) half) →
  ∃ (γ : Z → Gate) (R' : Set Z), Measurable (fun p : Z × ℂ => γ p.1 p.2) ∧ MeasurableSet R' ∧ R' ⊆ R ∧
    (∀ z ∈ R', ContinuousOn (γ z) withRails) ∧ ∀ z ∈ R, (∃ g, Lifts (f z) (q z) g) → z ∈ R' ∧ Lifts (f z) (q z) (γ z)

/-- The part of the half plane which three gates cut off, seen from the first one. -/
def commOf (g : Fin 3 → Gate) : Set Sph := connectedComponentIn (half \ ⋃ i, g i '' transverse) (g 0 ⟨-2, 1/2⟩)

/-- Three gates of the half plane which cut off one common part, with the start on its boundary. -/
structure Cross3 (g : Fin 3 → Gate) : Prop where
  cont : ∀ i, ContinuousOn (g i) withRails
  inj : ∀ i, InjOn (g i) withRails
  maps : ∀ i, MapsTo (g i) rect half
  rails : ∀ i, ∀ z ∈ withRails \ rect, ∃ s : Side, ∃ y ∈ s.ray, g i z = realPt y
  disj : ∀ i j, i ≠ j → Disjoint (g i '' withRails) (g j '' withRails)
  left : ∀ i, ∀ z ∈ rect, g i z ∈ commOf g ↔ z.re < 0
  zero : pt 0 ∈ closure (commOf g)

/-- What is asked of a chart of the common part on a Borel set of parameters. -/
structure CoreMap (h : SphereMap) : Prop where
  cont : ContinuousOn h (closure half)
  inj : InjOn h (closure half)
  maps : MapsTo h half half
  closed : MapsTo h (closure half) (closure half)

/-- **(3) A Borel core of three gates.** -/
def CoreStep : Prop := ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (g : Z → Fin 3 → Gate) (R : Set Z),
  (∀ i, Measurable fun p : Z × ℂ => g p.1 i p.2) → MeasurableSet R → (∀ z ∈ R, ∀ i, ContinuousOn (g z i) withRails) →
  ∃ (core : Z → SphereMap) (R' : Set Z), Measurable (fun p : Z × Sph => core p.1 p.2) ∧ MeasurableSet R' ∧ R' ⊆ R ∧
    (∀ z ∈ R', CoreMap (core z)) ∧
    ∀ z ∈ R, Cross3 (g z) → z ∈ R' ∧ StripChart (core z) (commOf (g z)) (pt 0) (core z pole)

/-! ## One chord -/

/-- One chord with the two first gates and the third one. -/
def OneChord (κ : Shape) (P : Junction → Junction → ((ℝ × ℝ) × Key → ChordData) → ((ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) →
    ((ℝ × ℝ) × Key → Fin 2 → Gate) → ((ℝ × ℝ) × Key × Key → ℂ → Sph) → MidChord → ℕ → ℝ → Prop) : Prop :=
  MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ => ∀ (N : ℕ) (B : ℝ) (alt : (ℝ × ℝ) × Key → ChordData)
    (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (g₀ : MidChord → Fin 2 → Gate) (g₁ : (ℝ × ℝ) × Key → Fin 2 → Gate)
    (G : (ℝ × ℝ) × Key × Key → ℂ → Sph) (x : MidChord), x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    FirstAtF J₀ J₁ κ alt phys g₀ g₁ x N B → FarGate J₀ J₁ κ x (G (x.key J₀ J₁ κ)) → P J₀ J₁ alt phys g₁ G x N B

/-- **(4) The third gate in the alternative chart**, and the common part of the three. -/
def RailStep (κ : Shape) : Prop := OneChord κ fun J₀ J₁ alt _ g₁ G x _ _ =>
  (∃ g, Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) g) ∧
  ∀ γ, Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) γ → Cross3 (trio (g₁ (trim J₀ J₁ κ x)) γ)

/-- **(5) The frame at one chord**, from a core of the three gates in the alternative chart: the change of charts carries core and gates to the chord. -/
def FrameStep (κ : Shape) : Prop := OneChord κ fun J₀ J₁ alt phys g₁ G x N B =>
  ∀ (core : (ℝ × ℝ) × Key → SphereMap) (γ : (ℝ × ℝ) × Key → Gate),
    Lifts (alt (trim J₀ J₁ κ x)).f (G (x.key J₀ J₁ κ)) (γ (trim J₀ J₁ κ x)) →
    Cross3 (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x))) →
    StripChart (core (trim J₀ J₁ κ x)) (commOf (trio (g₁ (trim J₀ J₁ κ x)) (γ (trim J₀ J₁ κ x)))) (pt 0) (core (trim J₀ J₁ κ x) pole) →
    ∃ (c₀ : SphereMap) (h₀ : Fin 3 → Gate), TrimFrameAt J₀ J₁ κ
      ⟨alt, core, fun z => trio (g₁ z) (γ z), fun _ => c₀, fun _ => h₀, fun k => trio (phys k) (G k)⟩ x N B

end IGBlueprint.Lib.N11_4Tfg
