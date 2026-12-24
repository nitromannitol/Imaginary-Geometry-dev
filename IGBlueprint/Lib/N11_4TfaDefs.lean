import IGBlueprint.Lib.N11_4TfgRoot
import IGBlueprint.Lib.N11_4BorelChart

/-! # Node 11.4, the middle comparison: the third gate, cut into six parts

`FarGateStep κ` (`N11_4TfgDefs`) from `SetStep`, `SideStep`, `ChartStep`, `RoomStep`, `PickStep`, `ReadStep`; assembly in `N11_4TfaRoot`.

Everything is read in the coordinates of the shields at the other end; `up J D` leads back to the picture. `lev J a` are the levels up to `a L` from the end.
Two things about a flank are not in the key or not in the trimmed record:
* its early part, up to its gate, is not in the record and not compact. It is covered by a fixed closed set `N` which holds the hull;
* after its first visit of the level `20L` it may come back as far as the level `6L`, and the key does not see this. By compactness these pieces keep a
  distance `2ε` from `N` and from the part of the flank up to its first visit of the level `8L`.
So the gate runs close to `N` and these first parts, and its ends lie on the FRONTS, between the first visits of the levels `8L` and `11L`.

* `Fat`: the fixed set `N`, and the places `Q t` of the central arcs of the flanks. `Flk`: the two near flanks of a key.
* `Reads`: what the labels say about one chord. `str`: the points which are joined to the far levels at a distance `2ε` from `N` and the first parts.
* `dom J N g`: the half plane without `N`, the near flanks, and two arcs of the circle of the level `20L`; it holds a fixed point beyond that level.
* `Cht`: its chart, with the corners of the circle at `0`, `1` and the other end at `∞`, and what lies over the line.
* `Arch`: a fixed gate of the half plane over an interval of the line. `Test`: it is a good gate in the chart. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

variable (J : Junction)

/-! ## The coordinates of the shields -/

/-- From the coordinates of the shields to the picture. -/
def up (D : ℝ) : SphereMap := dilation (Real.exp (J.e.sign * J.deep D))

/-- The levels up to `a L` from the end. -/
def lev (a : ℝ) : Set Sph := J.e.near (-(a * J.L))

def endPt : Sph := J.e.turn (pt 0)
def farPt : Sph := J.e.turn pole

/-- The corner of the circle of the level `20L` on the line, on the side `s` of the chart. -/
def corner (s : Side) : Sph := J.e.turn (realPt (s.sign * Real.exp (20 * J.L)))

/-- A point beyond the level `20L`. -/
def basePt : ℂ := (Real.exp (-(J.e.sign * (21 * J.L))) : ℂ) * Complex.I

/-- The arc of the circle about the end from the point `p` to the line, on the side `s` of the chart. -/
def outArc (s : Side) (p : Sph) : Set Sph :=
  {q | ∃ z w : ℂ, q = J.e.turn (pt z) ∧ p = J.e.turn (pt w) ∧ 0 ≤ z.im ∧ ‖z‖ = ‖w‖ ∧ s.sign * w.re ≤ s.sign * z.re}

/-- The flank on the side `s` of the chart. -/
def on (g : Side → Curve) (s : Side) : Curve := g (departSide J.e s)

def cut (N : Set Sph) (g : Side → Curve) : Set Sph :=
  halfᶜ ∪ N ∪ ⋃ s : Side, ((on J g s).trace ∪ outArc J s (on J g s).finish)

def dom (N : Set Sph) (g : Side → Curve) : Set Sph := N11_4BorelChart.region (cut J N g) (basePt J)

/-- The part of a flank up to its first visit of the level `8L`. -/
def first (c : Curve) : Set Sph := {p | ∃ u ∈ unitInterval, c.run u = p ∧ ∀ v ∈ Ico 0 u, c.run v ∈ lev J 8}

/-- The part of a flank between its first visits of the levels `8L` and `11L`. -/
def front (c : Curve) : Set Sph :=
  {p | ∃ u ∈ unitInterval, c.run u = p ∧ (∀ v ∈ Ico 0 u, c.run v ∈ lev J 11) ∧ ∃ v ∈ Icc 0 u, c.run v ∉ lev J 8}

/-- The part of a flank after its first visit of the level `11L`. -/
def last (c : Curve) : Set Sph := {p | ∃ u ∈ unitInterval, c.run u = p ∧ ∃ v ∈ Icc 0 u, c.run v ∉ lev J 11}

/-- What the gate goes round: the fixed set and the first parts of the flanks. -/
def core (N : Set Sph) (g : Side → Curve) : Set Sph := N ∪ ⋃ t, first J (g t)

/-- The distance, read towards the end. -/
def rdist (p q : Sph) : ℝ := ‖value (J.e.turn p) - value (J.e.turn q)‖

/-- The points which are joined to the far levels off the flanks, at a distance `2ε` from the core. -/
def str (N : Set Sph) (ε : ℝ) (g : Side → Curve) : Set Sph :=
  {p | ∃ γ : ℝ → Sph, ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 ∉ lev J 20 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
    γ u ∈ closure half ∧ γ u ≠ farPt J ∧ (∀ t, γ u ∉ (g t).trace) ∧ ∀ q ∈ core J N g, 2 * ε ≤ rdist J (γ u) q}

/-! ## The fixed sets, and the flanks -/

structure Fat (N : Set Sph) (Q : Side → Set Sph) : Prop where
  closed : IsClosed N
  conn : IsPreconnected N
  loc : SphereRiemann.LocConn N
  sub : N ⊆ closure half
  near : N ⊆ lev J 5
  base : endPt J ∈ N
  qClosed : ∀ t, IsClosed (Q t)
  qSub : ∀ t, Q t ⊆ closure half
  disj : Disjoint (Q .left) (Q .right)

/-- Two near flanks: each from the end to its first visit of the level `20L`. -/
structure Flk (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) (g : Side → Curve) : Prop where
  simple : ∀ t, (g t).Simple
  start : ∀ t, (g t).start = endPt J
  finish : ∀ t, (g t).finish ∈ extendedLevel J.e (-(20 * J.L))
  near : ∀ t, ∀ u ∈ Ico (0 : ℝ) 1, (g t).run u ∈ lev J 20
  sub : ∀ t, (g t).trace ⊆ closure half
  cover : ∀ t, (g t).trace ⊆ N ∪ Q t
  /-- after a visit of the level `8L` it stays beyond the level `6L`, on its central arc -/
  late : ∀ t, ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → (g t).run u ∉ lev J 8 → (g t).run v ∈ Q t ∧ (g t).run v ∉ lev J 6
  apart : ∀ t, ∀ p ∈ last J (g t), ∀ q ∈ core J N g, 2 * ε ≤ rdist J p q

/-- The two near flanks meet at the end only, and they reach the circle of the level `20L` in the right order. -/
structure Meet (g : Side → Curve) : Prop where
  only : (g .left).trace ∩ (g .right).trace ⊆ {endPt J}
  order : (value (J.e.turn (on J g .left).finish)).re < (value (J.e.turn (on J g .right).finish)).re

/-- The near flanks of the key of a chord. -/
def keyArcs (x : MidChord) : Side → Curve := fun t => J.nearArc (J.deep x.D₁) (x.c t)

/-- The near flanks of a trimmed record. -/
def recArcs (z : (ℝ × ℝ) × Key) : Side → Curve := fun t => J.nearArc (J.deep z.1.2) (z.2.1 t)

/-- Two pairs of flanks which look the same to the gate. -/
structure Alike (N : Set Sph) (g g' : Side → Curve) : Prop where
  cut : cut J N g' = cut J N g
  core : core J N g' = core J N g
  front : ∀ t, front J (g' t) = front J (g t)

/-- The box of the middle, in the picture. -/
def midArea (J₁ : Junction) (κ : Shape) (x : MidChord) : Set Sph :=
  dilation (Real.exp (J₁.e.sign * x.height₁ J₁ κ)) '' (J₁.box κ).F.box.area

/-- What the labels at the other end say about one chord. -/
structure Reads (J₀ J₁ : Junction) (κ : Shape) (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ) (x : MidChord) : Prop where
  flk : Flk J₁ N Q ε (keyArcs J₁ x)
  record : Alike J₁ N (keyArcs J₁ x) (recArcs J₁ (trim J₀ J₁ κ x))
  trimmed : ∀ t, up J₁ x.D₁ '' front J₁ (keyArcs J₁ x t) ⊆ ((trim J₀ J₁ κ x).2.1 t).trace
  hull : ∃ O : Set Sph, IsOpen O ∧ hull J₁ κ x.D₁ ⊆ O ∧ O ∩ closure half ⊆ up J₁ x.D₁ '' N
  late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ N11_4Tfg.hull J₁ κ x.D₁
  arcs : ∀ m, x.Arc J₀ J₁ κ m → m.trace ∩ up J₁ x.D₁ '' lev J₁ 15 ⊆ up J₁ x.D₁ '' str J₁ N ε (keyArcs J₁ x)
  /-- what the key does not see of a flank -/
  back : ∀ t, (x.c t).trace ∩ up J₁ x.D₁ '' lev J₁ 15 ⊆
    up J₁ x.D₁ '' ((keyArcs J₁ x t).trace ∪ str J₁ N ε (keyArcs J₁ x) \ lev J₁ 6)
  boxNear : midArea J₁ κ x ⊆ up J₁ x.D₁ '' lev J₁ 2
  boxOff : ∀ t, Disjoint (midArea J₁ κ x) (x.c t).trace

/-- The part of the half plane off the flanks which holds the box lies between the near flanks, up to the level `6L`. -/
def Inner (J₁ : Junction) (κ : Shape) (x : MidChord) : Prop :=
  ∀ b ∈ midArea J₁ κ x, connectedComponentIn (half \ ⋃ t, (x.c t).trace) b ∩ up J₁ x.D₁ '' lev J₁ 6 ⊆
    up J₁ x.D₁ '' dom J₁ ∅ (keyArcs J₁ x)

/-- **P1, the labels.** The fixed sets, and what they say about each chord. Reading of `Models` and `Central`, compactness; no plane topology. -/
def SetStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∃ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q ∧ 0 < ε ∧
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Reads J₀ J₁ κ N Q ε x

/-- **P2, the two sides of a chord.** The near flanks meet only at the end, in the right order, and the chord runs between them. Plane topology of the chord `x.d`. -/
def SideStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q → 0 < ε →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Reads J₀ J₁ κ N Q ε x →
      Meet J₁ (keyArcs J₁ x) ∧ Inner J₁ κ x

/-! ## The chart -/

/-- The chart is fixed by its values at `0`, `1` and `∞`. -/
structure Nrm (N : Set Sph) (g : Side → Curve) (f : SphereMap) : Prop where
  normal : N11_4BorelChart.Normal (dom J N g) (corner J .left) (corner J .right) (farPt J) f
  once : ∀ u ∈ closure half, ∀ v ∈ closure half, f u ∈ ({corner J .left, corner J .right, farPt J} : Set Sph) → f v = f u → v = u

/-- What the gate has to keep off: the far levels, and what is farther than `ε` from the core. An open set. -/
def off (N : Set Sph) (ε : ℝ) (g : Side → Curve) : Set Sph :=
  (closure (lev J 11))ᶜ ∪ {p | ∃ η > ε, ∀ q ∈ core J N g, η ≤ rdist J p q}

/-- The part over `off` which is seen from the other end. -/
def Wc (N : Set Sph) (ε : ℝ) (g : Side → Curve) (f : SphereMap) : Set Sph :=
  connectedComponentIn (closure half ∩ f ⁻¹' off J N ε g) pole

/-- The chart of the domain and what lies over the line: beyond `p` what the gate keeps off, between `p` and `q` the fronts of the two flanks, between
the two `q` the core. -/
structure Cht (N : Set Sph) (ε : ℝ) (g : Side → Curve) (f : SphereMap) (p q : Side → ℝ) : Prop extends Nrm J N g f where
  order : 0 ≤ p .left ∧ p .left < q .left ∧ q .left < q .right ∧ q .right < p .right ∧ p .right ≤ 1
  outer : ∀ y : ℝ, y ≤ p .left ∨ p .right ≤ y → f (realPt y) ∈ off J N ε g
  frontL : ∀ y ∈ Icc (p .left) (q .left), f (realPt y) ∈ front J (on J g .left)
  frontR : ∀ y ∈ Icc (q .right) (p .right), f (realPt y) ∈ front J (on J g .right)
  inner : ∀ y ∈ Icc (q .left) (q .right), f (realPt y) ∈ core J N g
  low : ∀ u ∈ closure half, f u ∉ closure (lev J 11) → u ∈ Wc J N ε g f
  stray : ∀ u ∈ closure half, f u ∈ str J N ε g → u ∈ Wc J N ε g f
  /-- a point of a front is seen once -/
  inj : ∀ t, ∀ u ∈ closure half, ∀ v ∈ closure half, f u ∈ front J (g t) → f v = f u → v = u

/-- **P3, the chart.** Plane topology of two arcs and a connected set; no labels, no chord. -/
def ChartStep : Prop := ∀ J : Junction, 0 < J.L → ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J N Q → 0 < ε →
  ∀ g : Side → Curve, Flk J N Q ε g → Meet J g → ∃ (f : SphereMap) (p q : Side → ℝ), Cht J N ε g f p q

/-! ## The gate -/

/-- The closed rectangle. -/
def full : Set ℂ := {z : ℂ | |z.re| ≤ 4 ∧ z.im ∈ Icc (0 : ℝ) 1}

/-- A gate of the half plane over an interval of the line, with its negative end outside. -/
structure Arch (γ : Gate) (a b : ℝ → ℝ) : Prop where
  cont : ContinuousOn γ full
  inj : InjOn γ full
  maps : ∀ z ∈ full, z.im ∈ Ioo (0 : ℝ) 1 → γ z ∈ half
  left : ∀ t ∈ Icc (-4 : ℝ) 4, γ ⟨t, 0⟩ = realPt (a t)
  right : ∀ t ∈ Icc (-4 : ℝ) 4, γ ⟨t, 1⟩ = realPt (b t)
  monoL : StrictMonoOn a (Icc (-4) 4)
  monoR : StrictAntiOn b (Icc (-4) 4)
  lt : a 4 < b 4

/-- The gate `γ` is good in the chart `f`. -/
structure Test (N : Set Sph) (ε δ H : ℝ) (g : Side → Curve) (f : SphereMap) (γ : Gate) (a b : ℝ → ℝ) : Prop where
  outer : ∀ y : ℝ, y ≤ a (-4) ∨ b (-4) ≤ y → f (realPt y) ∉ N
  railL : ∀ t ∈ Icc (-4 : ℝ) 4, f (realPt (a t)) ∈ front J (on J g .left)
  railR : ∀ t ∈ Icc (-4 : ℝ) 4, f (realPt (b t)) ∈ front J (on J g .right)
  inner : ∀ y ∈ Icc (a 4) (b 4), f (realPt y) ∈ closure (lev J 11)
  clear : ∀ z ∈ full, γ z ∉ Wc J N ε g f
  near : ∀ z ∈ full, f (γ z) ∈ closure (lev J 11)
  bound : ∃ α ∈ Icc δ 1, DifferentiableOn ℂ (value ∘ (f ∘ γ) ∘ stretch α) (rectA α) ∧
    δ ≤ ‖deriv (value ∘ (f ∘ γ) ∘ stretch α) rCenter‖ / ‖(value ∘ (f ∘ γ) ∘ stretch α) rCenter‖
  level : |level (f (γ rCenter))| ≤ H

/-- **P4, room for a gate.** A countable family of gates, chosen before the flanks, one of which is good in every chart. Conformal estimates only:
`N11_4Awg.thin`, `N11_4Awg.scale`, `N11_4Rga.uniform`, `N11_4Avg.rgate`. -/
def RoomStep : Prop := ∀ J : Junction, 0 < J.L → ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J N Q → 0 < ε →
  ∃ (δ H : ℝ) (γ : ℕ → Gate) (a b : ℕ → ℝ → ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ n, Arch (γ n) (a n) (b n)) ∧
    ∀ (g : Side → Curve) (f : SphereMap) (p q : Side → ℝ), Flk J N Q ε g → Meet J g → Cht J N ε g f p q →
      ∃ n, Test J N ε δ H g f (γ n) (a n) (b n)

/-- **P5, the Borel choice.** The first good gate of the family in the chart is a Borel function of the flanks, the same for flanks which look the same;
the near flanks of a record are Borel functions of it. Measurability only: `N11_4BorelChart.exists_borel_chart`, `N11_4Tch`. `Wc` is a component of an
open set, so to lie in it means that there is a finite chain of small discs. -/
def PickStep : Prop := ∀ J : Junction, 0 < J.L →
  (∀ t, Measurable fun z : (ℝ × ℝ) × Key => recArcs J z t) ∧
  ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J N Q → 0 < ε →
  ∀ (δ H : ℝ) (γ : ℕ → Gate) (a b : ℕ → ℝ → ℝ), (∀ n, Arch (γ n) (a n) (b n)) →
    ∃ pick : (Side → Curve) → ℂ → Sph, Measurable (fun p : (Side → Curve) × ℂ => pick p.1 p.2) ∧
      ∀ (g : Side → Curve) (f : SphereMap), Nrm J N g f → (∃ n, Test J N ε δ H g f (γ n) (a n) (b n)) →
        (∃ n, Test J N ε δ H g f (γ n) (a n) (b n) ∧ EqOn (pick g) (f ∘ γ n) full) ∧
        ∀ g' : Side → Curve, Alike J N g g' → EqOn (pick g') (pick g) full

/-- **P6, the clauses of `FarGate`.** A good gate in the chart of the near flanks is a third gate of the chord. Plane topology. -/
def ReadStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  ∀ (N : Set Sph) (Q : Side → Set Sph) (ε : ℝ), Fat J₁ N Q → 0 < ε →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → Reads J₀ J₁ κ N Q ε x → Meet J₁ (keyArcs J₁ x) → Inner J₁ κ x →
      ∀ (f : SphereMap) (p q : Side → ℝ), Cht J₁ N ε (keyArcs J₁ x) f p q →
        ∀ (δ H : ℝ) (γ : Gate) (a b : ℝ → ℝ), 0 < δ → Arch γ a b → Test J₁ N ε δ H (keyArcs J₁ x) f γ a b →
          FarGate J₀ J₁ κ x (up J₁ x.D₁ ∘ f ∘ γ)

end IGBlueprint.Lib.N11_4Tfa
