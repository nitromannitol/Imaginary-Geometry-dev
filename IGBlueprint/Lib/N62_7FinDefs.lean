import IGBlueprint.S62ChordsData
import IGBlueprint.Lib.N62_7FinCov
import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 62.7: the statement and the steps

The definitions of 62.5 and 62.7 which read `flipField` or `jointGraph` are repeated with the mirrored field `F` and the graph
`G` as parameters; `Open62_5` and `Goal62_7` are the statements.

The steps (each stands alone):
* `LiftStep` (almost sure): an interior flow line up to its landing has a simple logarithm seen from its seed;
* `SlitStep`: the law of the jumps and the seam give the deterministic data `Slit`;
* `GeomStep`: where the slit chart of a `Slit` is injective, and that genuine points are real;
* `BankStep`: the two lifts of the stem from the common seam, their terminal parts meet only at the seam;
* `WordStep`: the cumulatives of the words on the near and on the far bank, for both launches;
* `ChordStep` (almost sure): a legal chord avoids the near bank and visits the negative ray in order;
* `GoodStep`, `MeaStep`: the event of `ChordStep` and the chords of a random slit are measurable, so that almost sure facts for
  the conditional laws of 62.5 are almost sure;
* `FacingStep`: the last clause of 62.7 for one chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint

/-! ### The definitions of 62.5 and 62.7 with a free mirrored field and a free graph -/

section Param

variable (F : HField → HField) (G : (ℝ × Word) × HField → Curve)

/-- `Arrival.viewed`. -/
def viewed (a : Arrival) (s : Side) :=
  let f := moveField hWin (a.port s) 0 a.unzipped
  s.select (F f) f

/-- `Arrival.layer`. -/
def layer (a : Arrival) (j : ℕ) :=
  let f := shift (viewed F a a.chosen) (a.tilt j)
  if j < a.turns then targetField a.k (-a.width) f else f

/-- `Arrival.chord`. -/
def chord (a : Arrival) (j : ℕ) := G ((a.k,a.word j),layer F a j)

/-- `Arrival.inSlit`. -/
def inSlit (a : Arrival) (j : ℕ) :=
  if j < a.turns then (chord F G a j).map (targetMap (-a.width)) else chord F G a j

/-- `Arrival.copy`. -/
def copy (a : Arrival) (j : ℕ) := (inSlit F G a j).map (a.place a.chosen)

/-- `Arrival.completed`. -/
def completed (a : Arrival) :=
  ((List.range (a.turns+1)).map (copy F G a)).foldl Curve.join a.stem

/-- `Arrival.pieces`. -/
def pieces (a : Arrival) :=
  (∀ j ≤ a.turns, (a.word j).legal ∧
    (copy F G a j).start = realPt a.x ∧
    (copy F G a j).finish = (if j < a.turns then realPt a.x else pole)) ∧
  (a.index ≤ 0 → a.chosen = .right ∧ (a.turns : ℤ) = -a.index) ∧
  (1 ≤ a.index → a.chosen = .left ∧ (a.turns : ℤ) = a.index-1) ∧
  (completed F G a).start = pt a.z ∧ (completed F G a).finish = pole

/-- `Arrival.conditionalSlit`. -/
def conditionalSlit (A : HField → Arrival) (narrowRange : Prop) (J : Measure HField) :=
  ∀ᵐ g ∂J, let a := A g
           a.jumpLaw ∧ a.atSeam a.seam ∧
           HasLawOn J (fun h => (A h).unzipped) a.slitData.law ∧
           HasLawOn J (fun h => viewed F (A h) .right) (a.viewedData .right).law ∧
           (narrowRange → pieces F G a ∧
             ∀ j ≤ a.turns, PathOf a.k (a.word j) J
               (fun h => layer F (A h) j) (fun h => chord F G (A h) j))

/-- `returnLaw`. -/
def returnLaw (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) :=
  let A := outwardArrival K w u θ
  let P := (w.field K).restrict {g | (A g).regularHit}
  Conditional P (Arrival.record ∘ A) id (fun _ => conditionalSlit F G A (w.returnRange K)) ∧
  (w.returnRange K →
    Recovers P (fun g => ((A g).record,(A g).unzipped)) (fun g => completed F G (A g)) ∧
    ∀ᵐ g ∂P, let a := A g
             pieces F G a ∧ (6 ≤ K → a.turns = 0 ∧ (completed F G a).Simple))

/-- The statement of 62.5. -/
def Statement62_5 : Prop :=
  ∀ (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H) (_ht : θ ∈ Icc (π/2) (3*π/2)), returnLaw F G K w u θ

end Param

/-- `Arrival.oldCollars`, with no change. -/
def oldCollars (a : Arrival) :=
  let F := a.stem.hydroChart
  a.atSeam a.seam ∧ ∀ s, ∀ x ∈ uIoo a.seam (a.port s),
    ∃ δ > 0, InjOn F (pt '' (Metric.closedBall (x : ℂ) δ ∩ closure H))

/-- `Arrival.oldLifts`, with no change. -/
def oldLifts (a : Arrival) :=
  let P := coverOut (-a.z⁻¹)
  ∃ (L : BankPair) (t : Side → ℝ),
    ((L .left).map (coverShift 1) = L .right ∨
      (L .left).map (coverShift (-1)) = L .right) ∧
    (∀ s, (L s).Simple ∧ (L s).start = pt 0 ∧ (L s).openTrace ⊆ half ∧
      ContinuousOn P (L s).trace ∧ (L s).map P = a.stem ∧
      t s ∈ Ico 0 1 ∧ ((L s).part (t s) 1).map P = a.bankArc a.seam s) ∧
    let A := fun s => (L s).part (t s) 1
    (A .left).trace ∩ (A .right).trace = {(A .left).start} ∧
    (A .left).start = (A .right).start

/-- `Arrival.nearEnd`, with no change. -/
def nearEnd (a : Arrival) := a.chosen.sign*(a.seam-a.port a.chosen)

/-- `Arrival.oldFacing` for a chord `C` of the slit. -/
def facing (a : Arrival) (j : ℕ) (C : Curve) :=
  let q := C.map (a.place a.chosen)
  let E := Ioo (-a.width) (nearEnd a)
  let T := fun x => if j < a.turns then a.width*x/(x+a.width) else x
  Disjoint C.realTrace (Ioc (nearEnd a) 0 \ {0}) ∧
  realPt (nearEnd a) ∉ C.trace ∧
  (∀ x ∈ E, (a.word j).cum .left |T x| = -2+(j+1 : ℝ)*period a.k/lam a.k) ∧
  (∀ p ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo p 1,
    ∀ x ∈ E, ∀ y ∈ E, C.run p = realPt x → C.run t = realPt y → y < x) ∧
  (j < a.turns → q.start = realPt a.x ∧ q.finish = q.start ∧
    InjOn q.run (Ico (0 : ℝ) 1) ∧ InjOn q.run (Ioc (0 : ℝ) 1))

section Param

variable (F : HField → HField) (G : (ℝ × Word) × HField → Curve)

/-- `Arrival.oldFacing`. -/
def oldFacing (a : Arrival) (j : ℕ) :=
  let C := inSlit F G a j
  let q := copy F G a j
  let E := Ioo (-a.width) (nearEnd a)
  let T := fun x => if j < a.turns then a.width*x/(x+a.width) else x
  Disjoint C.realTrace (Ioc (nearEnd a) 0 \ {0}) ∧
  realPt (nearEnd a) ∉ C.trace ∧
  (∀ x ∈ E, (a.word j).cum .left |T x| = -2+(j+1 : ℝ)*period a.k/lam a.k) ∧
  (∀ p ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo p 1,
    ∀ x ∈ E, ∀ y ∈ E, C.run p = realPt x → C.run t = realPt y → y < x) ∧
  (j < a.turns → q.start = realPt a.x ∧ q.finish = q.start ∧
    InjOn q.run (Ico (0 : ℝ) 1) ∧ InjOn q.run (Ioc (0 : ℝ) 1))

theorem oldFacing_iff (a : Arrival) (j : ℕ) : oldFacing F G a j ↔ facing a j (inSlit F G a j) := Iff.rfl

/-- The statement of 62.7. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H) (_ht : θ ∈ Icc (π/2) (3*π/2)),
    ∀ᵐ g ∂w.field K,
      let a := outwardArrival K w u θ g
      a.regularHit → oldCollars a ∧ oldLifts a ∧
        (w.returnRange K → ∀ j ≤ a.turns, oldFacing F G a j)

end Param

/-- 62.5. -/
def Open62_5 : Prop := Statement62_5 N43_3Fin.flip N47_2Fin.jointGraph

/-- 62.7. -/
def Goal62_7 : Prop := Statement N43_3Fin.flip N47_2Fin.jointGraph

/-! ### The lift of the stem -/

/-- `T` is a simple logarithm of the curve `A` seen from its seed `z`. -/
structure LogLift (z : ℂ) (A : Curve) (T : ℝ → ℂ) : Prop where
  cont : ContinuousOn T (Ioc 0 1)
  inj : InjOn T (Ioc 0 1)
  exp : ∀ s ∈ Ioc (0 : ℝ) 1, Complex.exp (T s) = bb z (A.run s)

/-- **An interior flow line up to its landing has a simple logarithm.** -/
def LiftStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H →
    ∀ᵐ h ∂b.law, ∀ x : ℝ, Ray.closedAt hWin z (halfRay k θ b z h) (halfPath k θ b z h) →
      (halfPath k θ b z h).openTrace ⊆ half → (halfPath k θ b z h).finish = realPt x →
        ∃ T, LogLift z (halfPath k θ b z h) T

/-! ### The slit -/

/-- What is used about the slit of a landed curve `A` from `z` to `x`: the corners `e` and the seam `p`. -/
structure Slit (A : Curve) (z : ℂ) (x : ℝ) (e : Side → ℝ) (p : ℝ) : Prop where
  seed : z ∈ H
  start : A.start = pt z
  inner : A.openTrace ⊆ half
  finish : A.finish = realPt x
  hydro : A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart
  mid : p ∈ Ioo (e .left) (e .right)
  tip : {v : ℝ | A.hydroChart (realPt v) = realPt x} = {e .left, e .right}
  outL : BijOn (fun v : ℝ => (value (A.hydroChart (realPt v))).re) (Iio (e .left)) (Iio x)
  outR : BijOn (fun v : ℝ => (value (A.hydroChart (realPt v))).re) (Ioi (e .right)) (Ioi x)
  bank : ∀ s, ((linePiece p (e s)).map A.hydroChart).suffixOf A
  inj : ∀ s, InjOn A.hydroChart (realPt '' uIoo p (e s))

def SlitStep : Prop :=
  ∀ a : Arrival, a.z ∈ H → a.regularHit → a.jumpLaw → a.atSeam a.seam → Slit a.stem a.z a.x a.port a.seam

/-- The half-open bank `[p, e)` and one corner `e'`. -/
def dropped (p e e' : ℝ) : Set ℝ := (uIcc p e \ {e}) ∪ {e'}

/-- **The slit chart is injective off one half-open bank and one corner**, and genuine points are real. -/
def GeomStep : Prop :=
  ∀ (A : Curve) (z : ℂ) (x : ℝ) (e : Side → ℝ) (p : ℝ), Slit A z x e p →
    A.hydroChart pole = pole ∧
    (∀ v ∉ Icc (e .left) (e .right), ∃ y : ℝ, y ≠ x ∧ A.hydroChart (realPt v) = realPt y) ∧
    ∀ s s' : Side, InjOn A.hydroChart (closure half \ realPt '' dropped p (e s) (e s'))

/-- The second clause of 62.7 for a slit. -/
def Lifts (A : Curve) (z : ℂ) (e : Side → ℝ) (p : ℝ) : Prop :=
  let P := coverOut (-z⁻¹)
  ∃ (L : BankPair) (t : Side → ℝ),
    ((L .left).map (coverShift 1) = L .right ∨
      (L .left).map (coverShift (-1)) = L .right) ∧
    (∀ s, (L s).Simple ∧ (L s).start = pt 0 ∧ (L s).openTrace ⊆ half ∧
      ContinuousOn P (L s).trace ∧ (L s).map P = A ∧
      t s ∈ Ico 0 1 ∧ ((L s).part (t s) 1).map P = (linePiece p (e s)).map A.hydroChart) ∧
    let A := fun s => (L s).part (t s) 1
    (A .left).trace ∩ (A .right).trace = {(A .left).start} ∧
    (A .left).start = (A .right).start

/-- **The two lifts of the stem from the seam.** -/
def BankStep : Prop :=
  ∀ (A : Curve) (z : ℂ) (x : ℝ) (e : Side → ℝ) (p : ℝ) (T : ℝ → ℂ),
    Slit A z x e p → LogLift z A T → Lifts A z e p

/-! ### The chords -/

/-- The end of the near bank in the chart of the chord `j`. -/
def nearLen (a : Arrival) (j : ℕ) : ℝ :=
  if j < a.turns then a.width*(-nearEnd a)/(nearEnd a+a.width) else -nearEnd a

/-- **The cumulatives of the words on the two banks.** -/
def WordStep : Prop :=
  ∀ a : Arrival, flowing a.k → a.b.valid → Slit a.stem a.z a.x a.port a.seam → ∀ j ≤ a.turns,
    (∀ v ∈ Ioo 0 (nearLen a j), (a.word j).cum .left v = j*period a.k/lam a.k) ∧
    ∀ x ∈ Ioo (-a.width) (nearEnd a),
      (a.word j).cum .left |if j < a.turns then a.width*x/(x+a.width) else x| = -2+(j+1 : ℝ)*period a.k/lam a.k

/-- What is used about one chord whose near bank has length `r`. -/
structure Good (r : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt 0
  finish : c.finish = pole
  sub : c.trace ⊆ closure half
  clear : ∀ x ∈ Ico (-r) 0, realPt x ∉ c.trace
  order : ∀ p ∈ unitInterval, ∀ t ∈ unitInterval, p < t → ∀ x < (0 : ℝ), ∀ y < (0 : ℝ),
    c.run p = realPt x → c.run t = realPt y → y < x

/-- **A legal chord avoids a protected bank, its end, and visits the negative ray in order.** -/
def ChordStep : Prop :=
  ∀ (k : ℝ) (w : Word) (r m : ℝ), ordinary k → w.legal → 0 < r → avoid k ≤ m →
    (∀ v ∈ Ioo 0 r, w.cum .left v = m) → ∀ᵐ c ∂chordal k w, Good r c

/-- `Good` is a measurable condition, jointly in the length and the chord. -/
def GoodStep : Prop := MeasurableSet {p : ℝ × Curve | Good p.1 p.2}

/-- **The words, the layers and the chords are measurable**, although they are read with the corners of a random slit. -/
def MeaStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (P : Measure HField) (h : HField → HField), IsFiniteMeasure P → flowing k → b.valid →
    let A := fun g => (⟨k,θ,b,z,h g⟩ : Arrival)
    AEMeasurable (fun g => (A g).record) P → AEMeasurable (fun g => (A g).unzipped) P →
      (∀ᵐ g ∂P, Slit (A g).stem z (A g).x (A g).port (A g).seam) → ∀ j : ℕ,
        AEMeasurable (fun g => nearLen (A g) j) P ∧
          AEMeasurable (fun g => chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j) P

/-- The last clause of 62.7 for one chord. -/
def FacingStep : Prop :=
  ∀ (a : Arrival) (j : ℕ) (c : Curve), Slit a.stem a.z a.x a.port a.seam → Good (nearLen a j) c →
    (∀ x ∈ Ioo (-a.width) (nearEnd a),
      (a.word j).cum .left |if j < a.turns then a.width*x/(x+a.width) else x| = -2+(j+1 : ℝ)*period a.k/lam a.k) →
    facing a j (if j < a.turns then c.map (targetMap (-a.width)) else c)

end IGBlueprint.Lib.N62_7Fin
