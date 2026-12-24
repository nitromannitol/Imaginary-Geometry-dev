import IGBlueprint.Lib.N11_4SqgDefs

/-! # Node 11.4, the middle of a walk: the first end (`SetStepA`), cut into parts

`HullA`: what the two fixed sets of the first end have, in words of the labels only. `rayArc`, `arcX`, `arcY`, `famX`, `famY`: the arcs and their families.
* `HullStepA`: the sets exist (labels only, no copy, no state).
* `KeyStepA`: the arcs are Borel functions of the key and the same for equal records.
* `SiteStepA`: at a state the arcs lie in the families, and all clauses of `Site` but `order`.
* `HeldStepA`: the clauses after the first stroke.
* `OrderStep₀`, `OrderStepBox`, `OrderStepFree`: the clause `order` for the gate `0`, for the gate `1` at a boxed end, for the gate `1` at an end without a box.
`N11_4SqgARoot`: `SetStepA` from these. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Geo IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open Strand (Based)

variable {A : Scheme}

/-! ### The arcs -/

/-- The middle against the shields: its offset towards the end. -/
def offs (J : Junction) : ℝ := J.a * J.L - ((max J.a J.b : ℕ) : ℝ) * J.L

/-- The wall from the end up to the level `-20L`. -/
def rayArc (J : Junction) (s : Side) : Curve := (J.e.outward (alongRay s)).through (extendedLevel J.e (-(20 * J.L)))

/-- What the key sees of the middle after its last visit of `v`, in the coordinates of the shields. -/
def arcX (Φ : Strand A) (κ : Key × Key) : Curve :=
  movedTo Φ.a (offs Φ.J₀) ((Φ.J₀.A.mid Φ.J₀.i).B.fromV (movedTo Φ.a (-offs Φ.J₀) (κ.1.1 Φ.s.opp)))

/-- The second bank of the gate `1`: the crossing; the first walk after its last visit of `v`; the wall. -/
def arcY (Φ : Strand A) (κ : Key × Key) : Curve :=
  if Boxed Φ.i Φ.a Φ.u then zoomEnd Φ.a (Φ.h Φ.a) κ.1.2
  else if Twin Φ.i Φ.a Φ.u then (Φ.J₀.A.edge Φ.J₀.h Φ.s).B.fromV (κ.1.1 Φ.s) else rayArc Φ.J₀ Φ.s

/-- The two arcs of the gate `j`. -/
def arc₁ (Φ : Strand A) (j : Fin 3) (κ : Key × Key) : Curve := if j = 0 then rayArc Φ.J₀ Φ.s else arcX Φ κ
def arc₂ (Φ : Strand A) (_ : Fin 3) (κ : Key × Key) : Curve := arcY Φ κ

/-! ### Their families; `u` is the wall value at the end -/

def famX (J : Junction) : Set Curve := movedTo J.e (offs J) '' J.midK J.i

def famY (J : Junction) (i : Bool) (s : Side) : Set Curve :=
  if Boxed i J.e (J.p.wall s) then (J.edge J.h s).K else if Twin i J.e (J.p.wall s) then {c ∈ J.edgeK J.h s | c.trace ⊆ closure half} else {rayArc J s}

/-- The families of the gate `j`; at an end without a box there is no gate `0`. -/
def fam₁ (J : Junction) (i : Bool) (s : Side) (j : Fin 3) : Set Curve :=
  if j = 0 then if Boxed i J.e (J.p.wall s) then {rayArc J s} else ∅ else famX J

/-! ### The two sets -/

/-- The part `lo ≤ re`, `|im| ≤ 3/2` of a box. -/
def inner (F : BoxData) : Set Sph := F.box.F '' {z ∈ EndBox.frame | 3 / 2 ≤ z.re ∧ z.re ≤ 4 ∧ |z.im| ≤ 3 / 2}

/-- The part of a box where the crossings are, which a path does not see again. -/
def outer (F : BoxData) : Set Sph := interior (F.box.F '' {z ∈ EndBox.frame | z.re ≤ 3 / 2 ∧ |z.im| ≤ 2})

/-- **What the sets `N` and `C` of the first end have.** Coordinates of the shields; `N` holds what the records do not see, `C` all strokes. -/
structure HullA (J : Junction) (i : Bool) (s : Side) (N C : Set Sph) : Prop where
  pair : Pair N C
  deep : closure half ∩ closure (J.e.near (11 / 2 * J.L)) ⊆ N
  far : closure half \ J.e.near (-(6 * J.L)) ⊆ C
  /-- the middle up to its last visit of `v` -/
  mid : ∀ x, Uses (J.A.mid J.i) J.e x → (movedTo J.e (offs J) ((J.A.mid J.i).B.toV (J.e.outward x))).trace ⊆ N
  /-- a walk with a box up to its last visit of `v` before the first `w` -/
  front : Boxed i J.e (J.p.wall s) → ∀ c : Curve, c.trace ⊆ closure half → (J.edge J.h s).front c →
    ((J.edge J.h s).box.toV c).trace ⊆ N
  /-- the box and the strokes -/
  box : Boxed i J.e (J.p.wall s) → inner (J.edge J.h s) ⊆ C
  /-- the strokes: a member of the family from a point of the inner part of the box up to a point beyond `-20L`, as long as it keeps off the part where the crossings are -/
  cen : Boxed i J.e (J.p.wall s) → ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ r₀ ∈ unitInterval, ∀ t ∈ Icc r₀ 1, c.run r₀ ∈ inner (J.edge J.h s) →
    c.run t ∉ J.e.near (-(20 * J.L)) → (∀ r ∈ Icc r₀ t, c.run r ∈ closure half \ outer (J.edge J.h s)) → c.run '' Icc r₀ t ⊆ C
  /-- the first walk, where the second one follows it: up to its last visit of `v`, and as long as it has not come below the level `0` -/
  twin : Twin i J.e (J.p.wall s) → (∀ y, Uses (J.A.edge J.h s) J.e y → ((J.A.edge J.h s).B.toV (J.e.outward y)).trace ⊆ N) ∧
    ∀ c ∈ J.edgeK J.h s, c.start ∈ (J.edge J.h s).box.v → ∀ t ∈ unitInterval, (∀ r ∈ Icc 0 t, c.run r ∈ closure half ∩ closure (J.e.near 0)) → c.run t ∈ N
  /-- the wall, where the walk runs along it, up to the level `0` -/
  flat : Flat i J.e (J.p.wall s) → closure s.physicalRay ∩ closure (J.e.near 0) ⊆ N

/-! ### The parts -/

/-- What the parts use of the strand. -/
structure Sound (Φ : Strand A) : Prop where
  ok : Φ.OK (1000 * Φ.L)
  b₀ : Based Φ.p Φ.L A Φ.a Φ.J₀
  b₁ : Based Φ.p Φ.L A Φ.b Φ.J₁

/-- **A1. The two sets.** Labels only: `Models`, `Central`. -/
def HullStepA : Prop := ∀ (J : Junction) (i : Bool) (s : Side), J.OK → J.e = endA i → (∃ c, Uses (J.A.mid J.i) J.e c) →
  (∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → ∃ c, Uses (J.A.edge J.h t) J.e c) →
    ∃ N C, HullA J i s N C ∧ ∀ j : Fin 3, j ≠ 2 → Setup N C (fam₁ J i s j) (famY J i s)

/-- **A2. The arcs are Borel functions of the key**, the same for equal records. -/
def KeyStepA : Prop := ∀ {A : Scheme} (Φ : Strand A), Sound Φ → (∀ j, Measurable (arc₁ Φ j) ∧ Measurable (arc₂ Φ j)) ∧
  ∀ N₀ B₀ z z', Rdy Φ N₀ B₀ z → Rdy Φ N₀ B₀ z' → z.rf Φ = z'.rf Φ → ∀ j : Fin 3, j ≠ 2 → Act j z → Act j z' →
    arc₁ Φ j (key Φ z) = arc₁ Φ j (key Φ z') ∧ arc₂ Φ j (key Φ z) = arc₂ Φ j (key Φ z')

/-- **A3. The arcs at a state**: all clauses of `Site` but the order. -/
def SiteStepA : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (j : Fin 3) (N C : Set Sph), Sound Φ → HullA Φ.J₀ Φ.i Φ.s N C →
  Rdy Φ N₀ B₀ z → j ≠ 2 → Act j z → Ini (fam₁ Φ.J₀ Φ.i Φ.s j) (arc₁ Φ j (key Φ z)) ∧ Ini (famY Φ.J₀ Φ.i Φ.s) (arc₂ Φ j (key Φ z)) ∧
    (Order Φ z j N C (arc₁ Φ j (key Φ z)) (arc₂ Φ j (key Φ z)) → Site Φ (6 * Φ.L) z j N C (arc₁ Φ j (key Φ z)) (arc₂ Φ j (key Φ z)))

/-- **A4. After the first stroke.** -/
def HeldStepA : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph), Sound Φ → HullA Φ.J₀ Φ.i Φ.s N C →
  Rdy Φ N₀ B₀ z → z.μ ≠ .fresh → Boxed Φ.i Φ.a Φ.u → Held Φ z N C (arc₁ Φ 0 (key Φ z)) (arc₂ Φ 0 (key Φ z)) ∧ z.u.1.finish ∈ wnd Φ Φ.a

/-- **A5. The order for the gate `0`**: crossing, `N`, wall, on the side of the wall. -/
def OrderStep₀ : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph), Sound Φ → HullA Φ.J₀ Φ.i Φ.s N C →
  Rdy Φ N₀ B₀ z → z.μ = .fresh → Order Φ z 0 N C (arc₁ Φ 0 (key Φ z)) (arc₂ Φ 0 (key Φ z))

/-- **A6. The order for the gate `1` at a boxed end**: crossing, `N`, middle, on the other side; before and after the first stroke. -/
def OrderStepBox : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph), Sound Φ → HullA Φ.J₀ Φ.i Φ.s N C →
  Rdy Φ N₀ B₀ z → Boxed Φ.i Φ.a Φ.u → Order Φ z 1 N C (arc₁ Φ 1 (key Φ z)) (arc₂ Φ 1 (key Φ z))

/-- **A7. The order for the gate `1` at an end without a box**: the run of the path along the flank, `N`, middle. -/
def OrderStepFree : Prop := ∀ {A : Scheme} (Φ : Strand A) (N₀ : ℕ) (B₀ : ℝ) (z : Pt) (N C : Set Sph), Sound Φ → HullA Φ.J₀ Φ.i Φ.s N C →
  Rdy Φ N₀ B₀ z → ¬Boxed Φ.i Φ.a Φ.u → Order Φ z 1 N C (arc₁ Φ 1 (key Φ z)) (arc₂ Φ 1 (key Φ z))

end IGBlueprint.Lib.N11_4Sqg
