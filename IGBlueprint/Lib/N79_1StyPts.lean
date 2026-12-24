import IGBlueprint.Lib.N79_1FedPteTxt
import IGBlueprint.Lib.N79_1FedSndPts

/-!
# Second line of node 79.1: the texts for a repeated contact

The line `s₀` of the field `h` is the line of angle 0 of the field `h + pathAngle p s₀ * χ`. So the edge is read with this constant: `readAt` is the disk field in the half disc,
`stepsAt` are the data, both plus the constant. Then the line has the angle 0 and the wall, a turn of the path, has the angle `lowAngle p false k` (the difference), as on the first line,
and the chordal part `RawFlatS` is used as it is. For the second line the other changes are the word `refWordAt p I true` with its three marks, and the start.

`LateDoorAt s₀ κ`, `RootLateAt s₀ κ`, `LateEventAt s₀ κ`: the texts of `LateDoorS`, `RootLateS`, `LateEvent` for the line `s₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Sty

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedPtd IGBlueprint.Lib.N79_1FedPte IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.AnnularCut (halfDisc pathAngle)
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N24_2Fin (pc pd)

attribute [local instance] N22_1Fin.fldStd

/-- The data of the edge plus the angle of the line `s₀`. -/
def stepsAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℝ) : Steps := (I.edgeSteps p c ε).withHeight (pathAngle p s₀ * chi p.q)

/-- The disk field in the half disc of the edge plus the angle of the line `s₀`. -/
def readAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℝ) (φ : DiskField) : Fld (halfDisc c ε) := shift (readHalf p I c ε φ) (pathAngle p s₀ * chi p.q)

/-- The path `A` has run along the line of the edge with the data `c ε y` up to the repeated contact at the time `t`, and all contacts before are good. The
line is there at its time `τ`. -/
structure AtRepeatAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (x : ℝ) (h : Fld I.window) (A : Curve) (c ε y : ℚ) (a t τ : ℝ) : Prop where
  ok : OkAt s₀ p I (mid I x) c ε y
  pos : 0 < a
  lt : a < t
  lt1 : t < 1
  base : A.run t ∈ I.base
  rep : ¬ Fresh A t
  past : ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAtS s₀ p I h A t' (mid I x)
  near : A.run t ∈ N79_1Fed.disc c ε
  sub : (A.part a t).subarc (I.edgeLine p s₀ c ε y h)
  time : τ ∈ Ioc (0:ℝ) 1
  at_time : (I.edgeLine p s₀ c ε y h).run τ = A.run t

/-- The path stays on the line of the edge after the repeated contact, and the line does not end there. -/
def StaysOn (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (c ε y : ℚ) (t τ : ℝ) : Prop :=
  τ < 1 ∧ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ (I.edgeLine p s₀ c ε y h).trace

/-! ### The common space -/

/-- `P` couples the reference with a half-plane field which has, in the half disc of the edge, the values of the disk field. -/
structure CoupledAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (L : CircleWord → Measure DiskPair) (c ε : ℚ) (P : Measure (Cod × HField)) : Prop where
  fst : P.map Prod.fst = (L (refWordAt p I s₀)).map pc
  snd : P.map Prod.snd ≪ (stepsAt s₀ p I c ε).law
  same : ∀ᵐ ω ∂P, restrictField (halfDisc c ε) ω.2 = readAt s₀ p I c ε (pd ω.1).2

variable (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (x : ℝ) (c ε : ℚ) (κ : ℝ)

/-- The line `L` of angle 0 from the root. -/
def _root_.IGBlueprint.Lib.N79_1FedPsd.Idx.linAt (i : Idx) (h : HField) : Curve := (stepsAt s₀ p I c ε).line p.q (-(i.y : ℝ)) 0 h

/-- The line `M` from the same root, with the angle of the turn. -/
def _root_.IGBlueprint.Lib.N79_1FedPsd.Idx.walAt (i : Idx) (h : HField) : Curve := (stepsAt s₀ p I c ε).line p.q (-(i.y : ℝ)) (lowAngle p false i.m) h

structure _root_.IGBlueprint.Lib.N79_1FedPsd.Idx.OkAt (i : Idx) : Prop where
  near : |(i.y : ℝ) - c| < ε
  ready : ((stepsAt s₀ p I c ε).word p.q (-(i.y : ℝ)) 0).ready
  ready' : ((stepsAt s₀ p I c ε).word p.q (-(i.y : ℝ)) (lowAngle p false i.m)).ready
  turn : lowAngle p false i.m ≠ 0
  pos : 0 < i.ρ
  ball : |(i.o : ℝ) + c| + i.ρ < ε

/-- The path `A` and the line `L` meet at the wall in one door, at the times `t` and `τ`, and the path has run along `L` shortly before. -/
structure MeetsAt (i : Idx) (ω : Cod × HField) (A : Curve) (d : Door) (t τ : ℝ) : Prop where
  line : RefLineAt I x (pd ω.1).1 s₀ A
  wall : N79_1FedPsd.pastWall I x (pd ω.1).1 i.s i.k i.o i.ρ = wallOf (i.walAt s₀ p I c ε ω.2) i.o i.ρ
  on : d.On (wallOf (i.walAt s₀ p I c ε ω.2) i.o i.ρ) i.o i.ρ
  free : Free I x (pd ω.1).1 i.s d
  time : t ∈ Ioo (0:ℝ) 1
  time' : τ ∈ Ioo (0:ℝ) 1
  new : A.run t ∉ Past I x (pd ω.1).1 i.s
  at_path : d.At rot A t
  at_line : d.At id (i.linAt s₀ p I c ε ω.2) τ
  same : A.run t = rot ((i.linAt s₀ p I c ε ω.2).run τ)
  before : ∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' (i.linAt s₀ p I c ε ω.2).trace

/-- `Meets`, with the contact in the time `b` after `i.s`. -/
structure MeetsLateAt (i : Idx) (b : ℚ≥0) (ω : Cod × HField) (A : Curve) (d : Door) (t τ : ℝ) : Prop extends MeetsAt s₀ p I x c ε i ω A d t τ where
  short : Short κ i.s b (pd ω.1).1
  soon : A.run t ∈ Past I x (pd ω.1).1 ((i.s : ℝ≥0) + (b : ℝ≥0))

/-- The path leaves the line `L` at a common contact with the wall, in the time `b` after `i.s`. -/
def BadLateAt (i : Idx) (b : ℚ≥0) : Set (Cod × HField) :=
  {ω | ∃ (A : Curve) (d : Door) (t τ : ℝ), MeetsLateAt s₀ p I x c ε κ i b ω A d t τ ∧
    ¬ ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' (i.linAt s₀ p I c ε ω.2).trace}

/-! ### The three parts -/

/-- **Part: the bad set is an event.** -/
def LateEventAt (s₀ : Bool) (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), CoupledAt s₀ p I L c ε P →
    ∀ i : Idx, i.OkAt s₀ p I c ε → ∀ b : ℚ≥0, NullMeasurableSet (BadLateAt s₀ p I x c ε κ i b) P

/-- `LateGood`, asked only for the roots on the old side of the contact. -/
def LateGoodAt (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (x : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (c ε : ℚ) (κ : ℝ) (s b : ℚ≥0) (k : ℤ) (o ρ : ℝ) (d : Door)
    (z : Cod) : Prop :=
  d.On (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ) o ρ → Free I x (pd z).1 s d → Short κ s b (pd z).1 → ∀ A : Curve, RefLineAt I x (pd z).1 s₀ A → ∀ t ∈ Ioo (0:ℝ) 1,
    A.run t ∉ Past I x (pd z).1 s → A.run t ∈ Past I x (pd z).1 ((s : ℝ≥0) + (b : ℝ≥0)) → d.At rot A t →
      let g := d.read (chi p.q) (readAt s₀ p I c ε (pd z).2)
      ∀ y : ℚ, d.Fine p.q (V d.c d.ε g) y → d.Side rot A t k y →
        (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g) →
          ∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ rot '' d.trail p.q (V d.c d.ε g) y g

/-- **Part (law of the path given its past), with the side of the root.** -/
def LateDoorAt (s₀ : Bool) (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ V, Reader V → ∀ c ε : ℚ, 0 < ε →
    2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x → ∀ (s b : ℚ≥0), (2 * b : ℝ) ≤ κ^2 → ∀ (k : ℤ) (o ρ : ℚ), 0 < ρ → |(o : ℝ) + c| + ρ < ε →
      ∀ D : (ℕ → ℝ) → Door, ∀ [IsFiniteMeasure ((L (refWordAt p I s₀)).map pc)],
        Wallwise ((L (refWordAt p I s₀)).map pc) (fun z => code (N79_1FedPsd.pastWall I x (pd z).1 s k o ρ)) fun w z => LateGoodAt s₀ p I x V c ε κ s b k o ρ (D w) z

/-- **Part (order of the lines of the edge, and plane topology)**: at a repeated contact there are a root, a wall and a door; the wall and the past have the same turn. -/
def RootLateAt (s₀ : Bool) (κ : ℝ) : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
  ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → ∀ (c ε : ℚ) (P : Measure (Cod × HField)), CoupledAt s₀ p I L c ε P →
    ∀ᵐ ω ∂P, ∀ A : Curve, RefLineAt I x (pd ω.1).1 s₀ A → ∀ h : Fld I.window, restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (pd ω.1).2 →
      ∀ (y : ℚ) (a t τ : ℝ), AtRepeatAt s₀ p I x h A c ε y a t τ → τ < 1 ∧ ∃ i : Idx, i.OkAt s₀ p I c ε ∧ i.m = i.k ∧ ∃ (b : ℚ≥0) (d : Door) (τ' : ℝ), (2 * b : ℝ) ≤ κ^2 ∧
        MeetsLateAt s₀ p I x c ε κ i b ω A d t τ' ∧ ∃ O ∈ 𝓝 (A.run t), rot '' (i.linAt s₀ p I c ε ω.2).trace ∩ O ⊆ (I.edgeLine p s₀ c ε y h).trace

end IGBlueprint.Lib.N79_1Sty
