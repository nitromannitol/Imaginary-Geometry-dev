import IGBlueprint.Lib.S2_N11_4FreDefs
import IGBlueprint.Lib.S2_N11_4KeyData

/-!
# Node 11.4, the departure of the redrawn chord: the cut and the parts

The reference is the first middle between the two shields. The alternative domain is the one of the walk-free
departure (`FreeDomain`, whose cut `K₁`, box and hull `S` do not depend on the key) less the two flanks of the key.
A flank may be touched by the chord, and after its first visit of the level `20L` it may come back as far as the
level `5L` (`Staged`), so the gate must also keep off everything which is joined to the far side beyond `5L`.

The parts are the propositions `FlankStep`, `BaseStep`, `ChartStepR`, `MeasStep`, `GateStepU`, `MarkStepU`,
`ReverseStepU`, `FrontRoomStepU`, `UseStep`. Every constant is chosen before the key. `N11_4RdgRoot` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Rdg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

/-! ### The flanks of the key in the coordinates of the box -/

theorem shift_ne (J : Junction) :
    Real.exp (J.e.sign * ((((max J.a J.b : ℕ) : ℝ) - J.a) * J.L)) ≠ 0 := (Real.exp_pos _).ne'

/-- From the coordinates of the shields to those of the middle box. -/
def shiftH (J : Junction) : Sph ≃ₜ Sph := dilationHomeo (shift_ne J)

/-- The near part of the flank on the physical side `t`. -/
def bar (J : Junction) (k : Key) (t : Side) : Set Sph := shiftH J '' (k.1 t).trace

/-- What is cut out of the sphere for the key `k`. -/
def rcut (J : Junction) (K₁ : Set Sph) (k : Key) : Set Sph := keyCut (halfᶜ ∪ K₁) (shiftH J) k

/-- The whole flank of a chord on the physical side `t`. -/
def flk (J : Junction) (x : DepChord) (t : Side) : Set Sph := depShift J .redraw x '' (x.c t).trace

open Classical in
/-- The physical side `t` of the alternative domain near the end: the flank of the key where there is a shield, the
line where there is none. -/
def shoreOf (J : Junction) (k : Key) (t : Side) : Set Sph :=
  if J.e.wallValue (J.p.wall t) = 0 then closure t.physicalRay else bar J k t

/-- The cut and all levels beyond `5L` towards the center: what the gate has to keep off. -/
def off5 (J : Junction) (K₁ : Set Sph) : Set Sph := K₁ ∪ (J.e.near (-(5 * J.L)))ᶜ

/-- What the labels say about the two flanks of one chord; `P` is a closed set fixed before the chord. -/
structure FlankFacts (J : Junction) (P : Set Sph) (x : DepChord) : Prop where
  -- a side without shield
  wall : ∀ t, J.e.wallValue (J.p.wall t) = 0 →
    flk J x t ∩ J.e.near (-(20 * J.L)) ⊆ closure t.physicalRay ∧
    bar J (x.key J) t ⊆ closure t.physicalRay ∪ (J.e.near (-(19 * J.L)))ᶜ
  -- a side with a shield
  arc : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → (x.c t).Simple ∧ flk J x t ⊆ closure half ∧
    ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g '' Icc 0 1 = bar J (x.key J) t ∧
      g 0 = J.e.turn (pt 0) ∧ g 1 ∉ J.e.near (-(19 * J.L)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → g u ∉ Win J → g v ∉ J.e.near (-(5 * J.L))
  sub : ∀ t, J.e.wallValue (J.p.wall t) ≠ 0 → bar J (x.key J) t ⊆ flk J x t ∧
    flk J x t \ bar J (x.key J) t ⊆ (J.e.near (-(5 * J.L)))ᶜ
  inP : ∀ t, flk J x t ∩ J.e.near (-(14 * J.L)) ⊆ P

/-- The alternative domain of the key `k`. -/
structure RedrawDomain (J : Junction) (r₀ : ℝ) (K₁ U₀ S : Set Sph) (k : Key) (U : Set Sph) : Prop where
  comp : IsComp (rcut J K₁ k)ᶜ U
  sub : U ⊆ U₀
  inner : (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U
  conn : IsConnected (rcut J K₁ k)
  loc : SphereRiemann.LocConn (rcut J K₁ k)
  -- every point of the flanks and of the line in the window, off the cut, is seen once
  punct : ∀ p ∈ closure U, p ∉ K₁ → IsPreconnected (rcut J K₁ k \ {p})
  -- the end and the box are joined inside the fixed hull
  join : ∃ C ⊆ S, IsConnected C ∧ J.e.turn (pt 0) ∈ C ∧ (J.box .free).F.box.F ⟨1, 0⟩ ∈ C ∧
    C \ {J.e.turn (pt 0)} ⊆ U

/-- How the cut of the key lies to the flanks of a chord with this key. -/
structure KeyFits (J : Junction) (K₁ : Set Sph) (x : DepChord) : Prop where
  low : ∀ p ∈ rcut J K₁ (x.key J), p ∉ K₁ → p ∈ depCut J .redraw x
  apart : ∀ t, ∀ p ∈ closure half, p ∈ Win J → p ∈ shoreOf J (x.key J) t →
    p ∈ flk J x t.opp → p = J.e.turn (pt 0)

/-- What the parts inside the box use of an alternative chord. -/
structure BoxChart (J : Junction) (r : Side → ℝ) (r₀ : ℝ) (U : Set Sph) (a : ChordData) (b : Side → ℝ) : Prop where
  good : a.good
  region : a.region = U
  launch : a.launch = (J.box .free).F.point
  goal : a.goal = (J.box .free).F.fixed.launch
  word : ∀ s, a.w.atSide s = [(0, r s), (s.sign * b s, -r s)]
  pos : ∀ s, 0 < b s
  mark : ∀ s, a.f (realPt (s.sign * b s)) ∈
    ({(J.box .free).F.box.F ⟨r₀, 5 / 4⟩, (J.box .free).F.box.F ⟨r₀, -(5 / 4)⟩} : Set Sph)
  wall : ∀ u ∈ closure half, u ∉ half →
    (a.f u ∈ (J.box .free).F.box.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 5 / 4} ↔
      u = pole ∨ ∃ s : Side, ∃ x ∈ s.ray, u = realPt x ∧ b s < |x|)
  wall_inj : ∀ u ∈ closure half, ∀ v ∈ closure half,
    a.f u ∈ (J.box .free).F.box.F '' {z : ℂ | z.re = r₀ ∧ |z.im| < 8 / 5} → a.f v = a.f u → v = u

/-- The chart of the alternative domain of the key `k`, scaled so that the right mark is `1`. `ε` tells which
physical mark is the right one; `ℓ` are the ends of the first parts of the flanks. -/
structure RedrawChart (J : Junction) (r : Side → ℝ) (r₀ : ℝ) (K₁ : Set Sph) (ε : ℝ) (k : Key) (U : Set Sph)
    (a : ChordData) (b ℓ : Side → ℝ) : Prop extends BoxChart J r r₀ U a b where
  unit : b .right = 1
  side_mark : ∀ s, a.f (realPt (s.sign * b s)) = (J.box .free).F.box.F ⟨r₀, ε * (s.sign * (5 / 4))⟩
  short : ∀ s, 0 < ℓ s ∧ ℓ s < b s
  shore : ∀ s : Side, ∀ y ∈ s.ray, |y| < ℓ s →
    a.f (realPt y) ∈ shoreOf J k (departSide J.e s) ∧
    a.f (realPt y) ∈ Win J ∧ a.f (realPt y) ∉ K₁ ∧ a.f (realPt y) ≠ J.e.turn (pt 0)
  rest : ∀ u ∈ closure half, u ∉ half → u ∉ seg ℓ → a.f u ∈ off5 J K₁
  inj : ∀ u ∈ half ∪ seg ℓ, ∀ v ∈ closure half, a.f v = a.f u → v = u

/-- Where the gate lies: the core holds all connected sets over `S` which start at the end, and keeps off all
connected sets over `off5` which reach the line beyond `ℓ`. -/
structure Placed (J : Junction) (K₁ S : Set Sph) (ℓ : Side → ℝ) (Q : Partition 1) : Prop where
  fit : fitDom Q ⊆ half ∪ seg ℓ
  pole_off : pole ∉ closure Q.common
  cap : Q.inCap 0 pole
  holds : ∀ Y : Set Sph, IsPreconnected Y → Y ⊆ closure half → pt 0 ∈ Y → Q.d.f '' Y ⊆ S →
    Y ⊆ closure Q.common ∧ Disjoint Y Q.excluded
  keeps : ∀ W : Set Sph, IsPreconnected W → W ⊆ closure half → (∃ u ∈ W, u ∉ half ∧ u ∉ seg ℓ) →
    Q.d.f '' W ⊆ off5 J K₁ → Disjoint W (fitDom Q)

/-! ### The parts -/

/-- R1. The flanks. -/
def FlankStep : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) →
  ∃ P : Set Sph, IsClosed P ∧ halfᶜ ⊆ P ∧ Disjoint P (J.box .free).F.box.area ∧
    (∀ c ∈ J.midK J.i, Disjoint P c.trace) ∧
    ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x

/-- R2. The fixed cut and hull, and the domain of each key: plane topology. -/
def BaseStep : Prop := ∀ J : Junction, J.OK → (∃ c, Uses (J.box .redraw).X J.e c) →
  ∀ P : Set Sph, IsClosed P → halfᶜ ⊆ P → Disjoint P (J.box .free).F.box.area →
    (∀ c ∈ J.midK J.i, Disjoint P c.trace) →
    ∃ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S ∧ S ⊆ J.e.near (-(5 * J.L)) ∧
      ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x →
        KeyFits J K₁ x ∧ ∃ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U

/-- R3. The chart of the domain of a key. -/
def ChartStepR : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) → ∀ r : Side → ℝ, (∀ s, -2 < r s) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
        ∀ U, RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
          ∃ (a : ChordData) (b ℓ : Side → ℝ), RedrawChart J r r₀ K₁ ε (x.key J) U a b ℓ

/-- R4. The charts can be chosen measurably. -/
def MeasStep : Prop := ∀ J : Junction, J.OK → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ (r : Side → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) → ∃ alt : Key → ChordData, Measurable alt ∧
    ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S k U →
      RedrawChart J r r₀ K₁ ε k U a b ℓ → ∃ b' ℓ' : Side → ℝ, RedrawChart J r r₀ K₁ ε k U (alt k) b' ℓ'

/-- R5. The gate, with constants which do not depend on the key. -/
def GateStepU : Prop := ∀ J : Junction, J.OK → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  S ⊆ J.e.near (-(5 * J.L)) → ∀ (r : Side → ℝ) (ε : ℝ), ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧
    ∀ (k : Key) (U : Set Sph) (a : ChordData) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S k U →
      RedrawChart J r r₀ K₁ ε k U a b ℓ → ∃ (core : SphereMap) (gate : Fin 1 → Gate),
        (∀ N B, a.bounded N B → Partition.validW ⟨a, core, gate⟩ N B δ) ∧
        Placed J K₁ S ℓ ⟨a, core, gate⟩ ∧ |level (a.f (gate 0 rCenter))| ≤ H

/-- R6. The marks, uniformly. -/
def MarkStepU : Prop := ∀ J : Junction, J.OK → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → b .right = 1 →
      (∀ s, b s ∈ Icc δ δ⁻¹) ∧ ∀ c, halfChord c → c.Simple → c.map a.f ∈ (J.box .free).F.startEvent →
        (J.box .free).F.small.follows ((J.box .free).F.box.fromW (c.map a.f)) →
        ∀ s : Side, Disjoint c.trace (sBall (realPt (s.sign * b s)) δ)

/-- R7. The comparison of the reversed chord with the fixed one, uniformly. -/
def ReverseStepU : Prop := ∀ J : Junction, J.OK → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ (N : ℕ) (B δ H : ℝ), 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → ∃ E : Comparison 1, Comparison.validW E N B δ ∧ E.bands H ∧
      E.before.d = a.reverse ∧ E.alt.d = (J.box .free).F.fixed ∧ E.shieldsAll (J.box .free).F.rear

/-- R8. Room after a front, uniformly. -/
def FrontRoomStepU : Prop := ∀ J : Junction, J.OK → ∀ (r₀ : ℝ) (K₁ U₀ S : Set Sph), FreeDomain J r₀ K₁ U₀ S →
  ∀ r : Side → ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Set Sph) (a : ChordData) (b : Side → ℝ), U ⊆ U₀ →
    (J.box .free).F.box.F '' {z : ℂ | z.re ∈ Ioo (-1) r₀ ∧ |z.im| < 8 / 5} ⊆ U →
    BoxChart J r r₀ U a b → ∀ c, (J.box .free).F.front c → a.launch = c.start →
      (J.box .free).F.small.beyond a (fun _ => 0) δ c

/-- R9. The chart of the chord itself against the alternative one. -/
def UseStep : Prop := ∀ J : Junction, J.OK → ∀ (P : Set Sph) (r₀ : ℝ) (K₁ U₀ S : Set Sph),
  FreeDomain J r₀ K₁ U₀ S → S ⊆ J.e.near (-(5 * J.L)) →
  ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (x : DepChord), x.OK J .redraw r N₀ B₀ → FlankFacts J P x → KeyFits J K₁ x →
  ∀ (ε : ℝ) (U : Set Sph) (Q : Partition 1) (b ℓ : Side → ℝ), RedrawDomain J r₀ K₁ U₀ S (x.key J) U →
    RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ → (∃ N B δ, 0 < δ ∧ Partition.validW Q N B δ) → Placed J K₁ S ℓ Q →
      (∃ q ∈ fitDom Q, Q.d.f q ∈ (x.zoomed J .redraw).region) ∧
      (∀ q ∈ fitDom Q, Q.d.f q ∉ closure (depCut J .redraw x \ rcut J K₁ (x.key J))) ∧
      (∃ T : Set Sph, IsPreconnected T ∧ T ⊆ closure half ∧ pole ∈ T ∧
        (∃ u ∈ T, (x.zoomed J .redraw).f u = Q.d.f (Q.gate 0 (1 + rCenter))) ∧
        Disjoint ((x.zoomed J .redraw).f '' T) (Q.d.f '' (Q.gate 0 '' transverse))) ∧
      ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        (J.box .redraw).F.front (c.map (x.zoomed J .redraw).f) →
          (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧
            c'.map Q.d.f = c.map (x.zoomed J .redraw).f ∧
            (x.zoomed J .redraw).f '' c.trace ⊆ Q.d.f '' c'.trace) ∧
          ∀ u ∈ c.trace, ∀ v ∈ closure half,
            (x.zoomed J .redraw).f v = (x.zoomed J .redraw).f u → v = u

end Lib.N11_4Rdg
end IGBlueprint
