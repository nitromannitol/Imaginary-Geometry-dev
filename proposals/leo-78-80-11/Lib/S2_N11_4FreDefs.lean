import IGBlueprint.Lib.S2_N11_4FreeModel

/-!
# Node 11.4: the parts of the model of the walk-free departure

`FreeModelW` is `FreeModel` with one clause weaker: the far side of the gate is joined, off the gate, to a point
beyond the level `d`, instead of lying beyond `d` itself. `DepartureDesign` needs no more.

`FreeDomain`: the alternative domain `U` is a component of the complement of `halfᶜ ∪ K₁`. The closed connected
set `K₁` consists of all levels beyond `12L` towards the center, the block `r₀ ≤ re ≤ 9/2`, `|im| ≤ 8/5` of the box,
and the rest of the central part of a chord which uses the label. `S` holds all fronts.
`FreeChart`: its chart, from the end to the launch point `F (r₀, 0)` of the fixed chord, with its marks.
The `Step`s are the parts from which `N11_4FreAsm` assembles the model.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

/-- `FreeModel` with a weaker clause on the gate: its far side need only be JOINED to a point beyond the level `d`. -/
def FreeModelW (J : Junction) (r : Side → ℝ) : Prop :=
  ∃ (N : ℕ) (B δ H : ℝ), 0 < B ∧ 0 < δ ∧ 0 < H ∧
    ∃ (a : ChordData) (core : SphereMap) (gate : Fin 1 → Gate),
      let F := (J.box .free).F
      let Q : Partition 1 := ⟨a, core, gate⟩
      let W := J.e.near (-(20 * J.L))
      (Partition.validW Q N B δ ∧
        a.launch = F.point ∧
        F.changes a r δ ∧
        (∀ c, F.front c → a.launch = c.start → F.small.beyond a (fun _ => 0) δ c) ∧
        (∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
          E.before.d = a.reverse ∧ E.alt.d = F.fixed ∧ E.shieldsAll F.rear) ∧
        ((∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
          ∀ c ∈ F.K, ∀ u, F.rear u → F.segment u = c →
            (J.box .free).X.longer.beyond a.reverse (r ∘ Side.opp) δ u) ∧
        (∀ i, |level (a.f (gate i rCenter))| ≤ H)) ∧
      (∃ K : Set Sph, IsClosed K ∧ halfᶜ ⊆ K ∧ IsComp Kᶜ a.region ∧ a.f pole ∈ K ∧
        (∃ q ∈ fitDom Q, a.f q ∈ half) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ W) ∧
        (∀ q ∈ fitDom Q, a.f q ∈ K → a.f q ∉ half ∧ IsPreconnected (K \ {a.f q}))) ∧
      (∀ s : Side, ∀ y ∈ s.ray, realPt y ∈ fitDom Q →
        a.f (realPt y) ∉ closure (departSide J.e s.opp).physicalRay ∧
        a.f (realPt y) ≠ J.e.turn (pt 0) ∧ a.f (realPt y) ≠ J.e.turn pole ∧
        a.w.cum s |y| = r s) ∧
      (pole ∉ closure Q.common ∧ ∃ i, Q.inCap i pole ∧
        ∃ d < 20 * J.L, a.f '' (gate i '' transverse) ⊆ J.e.near (-d) ∧
          ∃ T : Set Sph, IsPreconnected T ∧ T ⊆ half ∩ W ∧ a.f (gate i (1 + rCenter)) ∈ T ∧
            Disjoint T (a.f '' (gate i '' transverse)) ∧ ∃ y ∈ T, y ∉ closure (J.e.near (-d))) ∧
      (∀ c : Curve, F.front c → c.trace ⊆ closure half → c.start = J.e.turn (pt 0) →
        c.trace ⊆ W) ∧
      (∀ c : Curve, F.front c → c.trace ⊆ W ∩ closure half → c.start = J.e.turn (pt 0) →
        c.Simple → ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
          c'.map a.f = c) ∧
      (∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half → F.front (c.map a.f) →
        c.trace ⊆ closure Q.common ∧ Disjoint c.trace Q.excluded)

/-- The levels up to `12L` towards the center: the alternative domain lies in it. -/
def Win (J : Junction) : Set Sph := J.e.near (-(12 * J.L))

/-- **P1, the alternative domain.** -/
structure FreeDomain (J : Junction) (r₀ : ℝ) (K₁ U S : Set Sph) : Prop where
  range : r₀ ∈ Ioo (5 / 2 : ℝ) 4
  launch : (J.box .free).F.fixed.launch = (J.box .free).F.box.F ⟨r₀, 0⟩
  goal : (J.box .free).F.fixed.goal = (J.box .free).F.box.F ⟨-1, 0⟩
  region : (J.box .free).F.fixed.region =
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 2}
  -- the cut
  closed : IsClosed K₁
  conn : IsConnected K₁
  loc : SphereRiemann.LocConn (halfᶜ ∪ K₁)
  far : (Win J)ᶜ ⊆ K₁
  low : K₁ ∩ halfᶜ ⊆ (Win J)ᶜ
  block : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Icc r₀ (9 / 2) ∧ |z.im| ≤ 8 / 5} ⊆ K₁
  -- the domain
  comp : IsComp (halfᶜ ∪ K₁)ᶜ U
  inner : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U
  shore : ∀ p ∈ halfᶜ, p ∈ Win J → ∀ᶠ q in 𝓝[half] p, q ∈ U
  -- the hull of the fronts
  hull : IsCompact S
  hull_half : S ⊆ closure half
  hull_off : Disjoint S K₁
  hull_in : S ∩ half ⊆ U
  base : J.e.turn (pt 0) ∈ S
  crossing : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1} ⊆ S
  outer : ∀ c, (J.box .free).F.outer.follows c → c.start ∈ (J.box .free).F.box.v →
    c.trace ⊆ closure half → c.trace ⊆ S

/-- The points of the line between the two bounds. -/
def seg (ℓ : Side → ℝ) : Set Sph := realPt '' Ioo (-ℓ .left) (ℓ .right)

/-- **P2, the chart of the alternative domain.** `b` are the marks, over the points `F (r₀, ± 5/4)`; `ℓ` are the
ends of the part of the line which lies on the line. -/
structure FreeChart (J : Junction) (r : Side → ℝ) (r₀ : ℝ) (K₁ U : Set Sph) (a : ChordData)
    (b ℓ : Side → ℝ) : Prop where
  good : a.good
  region : a.region = U
  launch : a.launch = (J.box .free).F.point
  goal : a.goal = (J.box .free).F.fixed.launch
  word : ∀ s, a.w.atSide s = [(0, r s), (s.sign * b s, -r s)]
  mark : ∀ s, a.f (realPt (s.sign * b s)) ∈
    ({(J.box .free).F.box.F ⟨r₀, 5 / 4⟩, (J.box .free).F.box.F ⟨r₀, -(5 / 4)⟩} : Set Sph)
  short : ∀ s, 0 < ℓ s ∧ ℓ s < b s
  -- the part of the line over the line
  shore : ∀ u ∈ closure half, u ∉ half → (a.f u ∉ K₁ ↔ u ∈ seg ℓ)
  edge : ∀ s : Side, a.f (realPt (s.sign * ℓ s)) ∉ Win J
  side : ∀ s : Side, ∀ y ∈ s.ray, |y| < ℓ s → a.f (realPt y) ∈ (departSide J.e s).physicalRay
  inj : ∀ u ∈ closure half, ∀ v ∈ closure half, a.f u ∉ K₁ → a.f v = a.f u → v = u
  -- the part over the wall `re = r₀` at the launch point of the fixed chord
  wall : ∀ u ∈ closure half, u ∉ half →
    (a.f u ∈ (J.box .free).F.box.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 5 / 4} ↔
      u = pole ∨ ∃ s : Side, ∃ x ∈ s.ray, u = realPt x ∧ b s < |x|)
  wall_inj : ∀ u ∈ closure half, ∀ v ∈ closure half,
    a.f u ∈ (J.box .free).F.box.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 8 / 5} → a.f v = a.f u → v = u

/-! ### The parts -/

/-- P1. The label must be used by some chord: otherwise the outer tube may go all round the box. -/
def DomainStep : Prop := ∀ (J : Junction), J.OK → (∃ c, Uses (J.box .free).X J.e c) →
  ∃ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S

/-- P2. -/
def ChartStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ r : Side → ℝ, (∀ s, -2 < r s) →
    ∃ (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ

/-- P3, in the chart alone: a gate round a given compact set, with its rails on a given interval. -/
def GateStep : Prop := ∀ d : ChordData, d.good → ∀ ℓ : Side → ℝ, (∀ s, 0 < ℓ s) →
  (∀ s : Side, ∀ m ∈ d.w.marks, m ∈ s.ray → ℓ s ≤ |m|) →
  ∀ T : Set Sph, IsCompact T → T ⊆ half ∪ seg ℓ →
    ∃ (core : SphereMap) (gate : Fin 1 → Gate) (δ : ℝ), 0 < δ ∧
      let Q : Partition 1 := ⟨d, core, gate⟩
      (∀ N B, d.bounded N B → Partition.validW Q N B δ) ∧
      T ⊆ closure Q.common ∧ Disjoint T Q.excluded ∧ fitDom Q ⊆ half ∪ seg ℓ ∧
      pole ∉ closure Q.common ∧ Q.inCap 0 pole ∧
      ∃ C ⊆ half, IsPreconnected C ∧ gate 0 (1 + rCenter) ∈ C ∧ Disjoint C (gate 0 '' transverse) ∧
        realPt (ℓ .right) ∈ closure C

/-- A curve in the hull of the fronts is drawn in the chart. -/
def LiftStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    ∀ c : Curve, c.Simple → c.start = J.e.turn (pt 0) → c.trace ⊆ S →
      ∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧ c'.map a.f = c

/-- The marks stay away from the completed fronts. -/
def MarkStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c, halfChord c → c.Simple → c.map a.f ∈ (J.box .free).F.startEvent →
      (J.box .free).F.small.follows ((J.box .free).F.box.fromW (c.map a.f)) →
      ∀ s : Side, Disjoint c.trace (sBall (realPt (s.sign * b s)) δ)

/-- P4, the comparison of the reversed chord with the fixed one near the launch point of the latter. -/
def ReverseStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    ∃ (N : ℕ) (B δ H : ℝ), 0 < δ ∧ ∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
      E.before.d = a.reverse ∧ E.alt.d = (J.box .free).F.fixed ∧ E.shieldsAll (J.box .free).F.rear

/-- P5, room after a front, uniformly over the fronts. -/
def FrontRoomStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c, (J.box .free).F.front c → a.launch = c.start →
      (J.box .free).F.small.beyond a (fun _ => 0) δ c

/-- P6, room after a rear segment, uniformly over the crossings. -/
def RearRoomStep : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
      (J.box .free).F.segment u = c →
      (J.box .free).X.longer.beyond a.reverse (r ∘ Side.opp) δ u

end Lib.N11_4Fre
end IGBlueprint
