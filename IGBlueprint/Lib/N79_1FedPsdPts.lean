import IGBlueprint.Lib.N79_1FedCon
import IGBlueprint.Lib.N79_1FedRdr
import IGBlueprint.Lib.N79_1FedCht
import IGBlueprint.Lib.N79_1FedUni
import IGBlueprint.Lib.N79_1FedSrpPts
import IGBlueprint.Lib.N79_1RulBasTwo

/-!
# `PathSide` of node 79.1: the texts

At a repeated contact `Y` the path `A` touches an earlier turn of itself. Near `Y` this turn is the trace of a line `M` of the half-plane field, with the angle of the turn. Let `L`
be the line of angle 0 from the root of `M`. The set `K = M ∩ (closed ball)` is the *wall*; it is also a piece of the past of `A`. A `Door` is a chart of the domain at the wall.

* `PathDoor`: given the wall, the path `A` after its past is in the door a line of a field with constant data (law of the path given its past).
* `RawDoor`: given the wall, `L` is in the door such a line too (law of `L` given `M`, node 5.3).
* `RootDoor`: at a repeated contact there are such a root, wall and door, and near `Y` the line `L` is the given line of the edge.
* `DoorList`: countably many doors are enough for one wall. `ValueRead`: the constant is read from the field. `BadEvent`: the bad set is an event.

Two lines of one field do not branch, so `A` stays on `L`. No common law of the past of `A` and the line `L` is used: both laws are read given the wall only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPsd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N21_1Pair (RadialCode)
open IGBlueprint.Lib.N24_2Fin (pc pd)

attribute [local instance] N22_1Fin.fldStd

/-! ### Doors -/

/-- A chart `Θ` on a half disc about the real point `-c`, with a branch `α` of the argument of its derivative. -/
structure Door where
  c : ℚ
  ε : ℚ
  Θ : ℂ → ℂ
  α : ℂ → ℝ

namespace Door

variable (d : Door)

/-- The half disc of radius `2ε`, with its flat side. -/
def low : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + (d.c : ℝ)‖ < 2 * (d.ε : ℝ)}

/-- The half disc of radius `ε`, with its flat side. -/
def core : Set ℂ := {ζ | 0 ≤ ζ.im ∧ ‖ζ + (d.c : ℝ)‖ < (d.ε : ℝ)}

/-- `d` is a chart at the wall `K`: the flat side goes into `K`, the open half disc goes to the ball about `o`, into the half-plane and off `K`. -/
structure On (K : Set ℂ) (o ρ : ℝ) : Prop where
  pos : 0 < d.ε
  cont : ContinuousOn d.Θ d.low
  inj : InjOn d.Θ d.low
  diff : DifferentiableOn ℂ d.Θ (points (halfDisc d.c (2 * (d.ε : ℝ))))
  lift : Lift (points (halfDisc d.c (2 * (d.ε : ℝ)))) d.Θ d.α
  wall : ∀ x : ℝ, |x + d.c| < 2 * (d.ε : ℝ) → d.Θ x ∈ K
  room : ∀ ζ ∈ d.low, 0 < ζ.im → d.Θ ζ ∉ K ∧ 0 < (d.Θ ζ).im ∧ ‖d.Θ ζ - o‖ < ρ

/-- A field, read in the door. -/
def read {U : Window} (χ : ℝ) (g : Fld U) : Fld (halfDisc d.c d.ε) := coordField (halfDisc d.c d.ε) d.Θ d.α χ g

/-- The curve `C` is at its time `t` at the wall, inside the door, and it stays in the door near this time. The plane of `C` is read by `f`. -/
def At (f : Sph → Sph) (C : Curve) (t : ℝ) : Prop :=
  (∃ x : ℝ, |x + d.c| < d.ε ∧ C.run t = f (pt (d.Θ x))) ∧ ∀ᶠ u in 𝓝 t, C.run u ∈ (fun ζ => f (pt (d.Θ ζ))) '' d.core

end Door

/-- The constant height `v` on the real line. -/
def flat (v : ℝ) : Steps := ⟨fun _ => v, ∅⟩

/-- The line of the field with the constant data `v` from the height `y`, up to its exit from the half disc. -/
def flatLine (q v : ℝ) (c ε y : ℚ) : Fld (halfDisc c ε) → Curve := Classical.epsilon (Reads q (flat v) c ε y)

/-- The image under the door of the line from the height `y`. -/
def Door.trail (d : Door) (q v : ℝ) (y : ℚ) (g : Fld (halfDisc d.c d.ε)) : Set Sph :=
  {w | ∃ ζ ∈ d.low, pt ζ ∈ (flatLine q v d.c d.ε y g).trace ∧ w = pt (d.Θ ζ)}

/-- A rational height in the half disc of the door from which a line starts. -/
def Door.Fine (d : Door) (q v : ℝ) (y : ℚ) : Prop := |(y : ℝ) - d.c| < d.ε ∧ ((flat v).word q (-(y : ℝ)) 0).ready

/-- `V c ε` reads the constant from the field in the half disc. -/
def Reader (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) : Prop := ∀ c ε : ℚ, 0 < ε → Measurable (V c ε) ∧
  ∀ v : ℝ, ∀ᵐ h ∂(flat v).law, V c ε (restrictField (halfDisc c ε) h) = v

/-! ### Walls -/

/-- A set of the plane as a point of a standard space: the distances to a dense sequence. -/
def code (K : Set ℂ) : ℕ → ℝ := fun n => infDist (TopologicalSpace.denseSeq ℂ n) K

/-- The piece of the curve `M` in the closed ball. -/
def wallOf (M : Curve) (o ρ : ℝ) : Set ℂ := {ζ | ζ ∈ closedBall (o : ℂ) ρ ∧ pt ζ ∈ M.trace}

/-- The wall is connected with the complement of the open half ball. Then the components of the half ball off the wall are simply connected. -/
def Linked (K : Set ℂ) (o ρ : ℝ) : Prop := IsPreconnected (K ∪ {ζ | 0 < ζ.im ∧ ‖ζ - o‖ < ρ}ᶜ)

/-- The path of the reference up to the radial time `s`. -/
def Past (I : AnnularCut) (x : ℝ) (r : Radial) (s : ℝ≥0) : Set Sph :=
  {w | ∃ (A : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ), Rp I x r A τ Pt ∧ ∃ u : ℝ≥0, u ≤ s ∧ u ≤ τ ∧ w = pt (Pt u)}

/-- The point of the strip `k` turns above the point `ζ` of the half-plane. -/
def lift (k : ℤ) (ζ : ℂ) : Sph := pt (-Complex.I * ζ + (k * (2 * π) : ℝ) * Complex.I)

/-- The piece of the past in the closed ball, lowered by `k` turns. -/
def pastWall (I : AnnularCut) (x : ℝ) (r : Radial) (s : ℝ≥0) (k : ℤ) (o ρ : ℝ) : Set ℂ :=
  {ζ | ζ ∈ closedBall (o : ℂ) ρ ∧ lift k ζ ∈ Past I x r s}

/-- No turn of the past is in the open door. -/
def Free (I : AnnularCut) (x : ℝ) (r : Radial) (s : ℝ≥0) (d : Door) : Prop :=
  ∀ ζ ∈ d.low, 0 < ζ.im → ∀ j : ℤ, lift j (d.Θ ζ) ∉ Past I x r s

/-- `S k ω` holds almost surely given `K = k`, for almost every `k`. Only the sets `S k` for one `k` are looked at. -/
def Wallwise {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] (P : Measure Ω) [IsFiniteMeasure P] (K : Ω → X)
    (S : X → Ω → Prop) : Prop :=
  AEMeasurable K P ∧ ∀ᵐ k ∂P.map K, ∀ᵐ ω ∂condDistrib id K P k, S k ω

/-! ### The two laws -/

/-- The codes of the pairs (radial path, disk field). -/
abbrev Cod := RadialCode × DiskField

instance : Nonempty Cod := ⟨pc (default, 0)⟩

/-- **In the door the path goes on along each line which it has followed up to the wall.** -/
def PathGood (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (s : ℝ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → ∀ A : Curve, RefLine I x (pd z).1 A → ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∉ Past I x (pd z).1 s →
    d.At rot A t →
      let g := d.read (chi p.q) (readHalf p I c ε (pd z).2)
      ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Part (law of the path given its past).** For each choice of one door for each wall. -/
def PathDoor : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (s : ℚ≥0) (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε → ∀ D : (ℕ → ℝ) → Door,
      ∀ [IsFiniteMeasure ((L (refWord p I)).map pc)],
        Wallwise ((L (refWord p I)).map pc) (fun z => code (pastWall I x (pd z).1 s k o ρ)) fun κ z => PathGood p I x V c ε s k o ρ (D κ) z

/-- **In the door the line `L` is near each contact with the wall a line of the field with constant data.** -/
def RawGood (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (b : Steps) (x θ₁ θ₂ o ρ : ℝ) (d : Door) (h : HField) : Prop :=
  d.On (wallOf (b.line q x θ₂ h) o ρ) o ρ → ∀ τ ∈ Ioo (0:ℝ) 1, d.At id (b.line q x θ₁ h) τ →
    let g := d.read (chi q) h
    ∃ y : ℚ, d.Fine q (V d.c d.ε g) y ∧
      ∃ O ∈ 𝓝 ((b.line q x θ₁ h).run τ), ∀ w ∈ O, w ∈ (b.line q x θ₁ h).trace ↔ w ∈ d.trail q (V d.c d.ε g) y g

/-- **Part (chordal): the line `L` given the line `M`** from the same root with another angle. It comes from node 5.3 and `ContactStep`. -/
def RawDoor : Prop := ∀ q : ℝ, flowing q → ∀ V, Reader V → ∀ b : Steps, b.valid → ∀ x θ₁ θ₂ : ℝ, θ₁ ≠ θ₂ → (b.word q x θ₁).ready → (b.word q x θ₂).ready →
  ∀ (o ρ : ℚ), 0 < ρ → ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure b.law],
    Wallwise b.law (fun h => code (wallOf (b.line q x θ₂ h) o ρ)) fun κ h => RawGood q V b x θ₁ θ₂ o ρ (D κ) h

/-! ### The common space -/

/-- `P` couples the reference with a half-plane field which has, in the half disc of the edge, the values of the disk field. -/
structure Coupled (p : PairParameters) (I : AnnularCut) (L : CircleWord → Measure DiskPair) (c ε : ℚ) (P : Measure (Cod × HField)) : Prop where
  fst : P.map Prod.fst = (L (refWord p I)).map pc
  snd : P.map Prod.snd ≪ (I.edgeSteps p c ε).law
  same : ∀ᵐ ω ∂P, restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2

/-- The rational data: the root `y`, the turn `m` of `M`, the radial time `s`, the turn `k` of the past, the ball. -/
structure Idx where
  y : ℚ
  m : ℤ
  s : ℚ≥0
  k : ℤ
  o : ℚ
  ρ : ℚ

instance : Countable Idx := by
  have h : Function.Injective fun i : Idx => (i.y, i.m, i.s, i.k, i.o, i.ρ) := fun i j e => by
    cases i; cases j; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e; rfl
  exact h.countable

variable (p : PairParameters) (I : AnnularCut) (x : ℝ) (c ε : ℚ)

/-- The line `L` of angle 0 from the root. -/
def Idx.lin (i : Idx) (h : HField) : Curve := (I.edgeSteps p c ε).line p.q (-(i.y : ℝ)) 0 h

/-- The line `M` from the same root, with the angle of the turn. -/
def Idx.wal (i : Idx) (h : HField) : Curve := (I.edgeSteps p c ε).line p.q (-(i.y : ℝ)) (lowAngle p false i.m) h

structure Idx.Ok (i : Idx) : Prop where
  near : |(i.y : ℝ) - c| < ε
  ready : ((I.edgeSteps p c ε).word p.q (-(i.y : ℝ)) 0).ready
  ready' : ((I.edgeSteps p c ε).word p.q (-(i.y : ℝ)) (lowAngle p false i.m)).ready
  turn : lowAngle p false i.m ≠ 0
  pos : 0 < i.ρ
  ball : |(i.o : ℝ) + c| + i.ρ < ε

/-- The path `A` and the line `L` meet at the wall in one door, at the times `t` and `τ`, and the path has run along `L` shortly before. -/
structure Meets (i : Idx) (ω : Cod × HField) (A : Curve) (d : Door) (t τ : ℝ) : Prop where
  line : RefLine I x (pd ω.1).1 A
  wall : pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ = wallOf (i.wal p I c ε ω.2) i.o i.ρ
  on : d.On (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ
  free : Free I x (pd ω.1).1 i.s d
  time : t ∈ Ioo (0:ℝ) 1
  time' : τ ∈ Ioo (0:ℝ) 1
  new : A.run t ∉ Past I x (pd ω.1).1 i.s
  at_path : d.At rot A t
  at_line : d.At id (i.lin p I c ε ω.2) τ
  same : A.run t = rot ((i.lin p I c ε ω.2).run τ)
  before : ∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace

/-- The path leaves the line `L` at a common contact with the wall. -/
def Bad (i : Idx) : Set (Cod × HField) :=
  {ω | ∃ (A : Curve) (d : Door) (t τ : ℝ), Meets p I x c ε i ω A d t τ ∧ ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.lin p I c ε ω.2).trace}

variable {p I x c ε}

/-- **Part (order of the lines of the edge, and plane topology).** At a repeated contact there are a root, a wall and a door; near the contact `L` is the
given line of the edge, and this line does not end there. -/
def RootDoor : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLine I x (pd ω.1).1 A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeat p I x h A c ε y a t τ → τ < 1 ∧ ∃ i : Idx, i.Ok p I c ε ∧ ∃ (d : Door) (τ' : ℝ), Meets p I x c ε i ω A d t τ' ∧
        ∃ O ∈ 𝓝 (A.run t), rot '' (i.lin p I c ε ω.2).trace ∩ O ⊆ (I.edgeLine p false c ε y h).trace

/-- **Part (complex analysis): countably many doors are enough.** The components of the half ball off the wall are simply connected. -/
def DoorList : Prop := ∀ (K : Set ℂ) (o ρ : ℝ), IsClosed K → Linked K o ρ → ∃ D : ℕ → Door, ∀ d : Door, d.On K o ρ → ∀ x : ℝ, |x + d.c| < d.ε →
  ∃ n, (D n).On K o ρ ∧ (D n).Θ '' (D n).low ⊆ d.Θ '' d.low ∧ ∃ x' : ℝ, |x' + (D n).c| < (D n).ε ∧ (D n).Θ x' = d.Θ x ∧
    (D n).Θ '' (D n).core ∈ 𝓝[d.Θ '' d.core] (d.Θ x)

/-- **Part: the constant is read from the field.** -/
def ValueRead : Prop := ∃ V, Reader V

/-- **Part: the bad set is an event.** (It is the projection of a Borel set of a Polish space.) -/
def BadEvent : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), Coupled p I L c ε P →
    ∀ i : Idx, i.Ok p I c ε → NullMeasurableSet (Bad p I x c ε i) P

end IGBlueprint.Lib.N79_1FedPsd
