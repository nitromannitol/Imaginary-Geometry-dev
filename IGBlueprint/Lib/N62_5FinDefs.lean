import IGBlueprint.Lib.Stm62_1
import IGBlueprint.Lib.N62_7FinAsm
import IGBlueprint.Lib.N62_2FinChr
import IGBlueprint.Lib.N62_2FinMea

/-!
# Node 62.5: the target and the steps

The target is `N62_7Fin.Open62_5`, the statement of 62.5. Inputs: only 62.1 (the corners, the index
and the jumps at a regular landing). The steps (each stands alone):

* `SeamStep` (deterministic): a landed ray has exactly one seam between its corners, and near every point of an open bank the chart is
  read on one bank of a past of the ray;
* `LawStep`: given the landing record, the unzipped field has the law of the data of the slit;
* `ViewStep`: the pushforwards of that law: the field seen from the eastern corner, and the field of every chord;
* `LegalStep`: in the return range the words of all chords are legal;
* `EndsStep`: the end points of the copies of the chords and of the completed curve;
* `RecoverStep`: the completed curve is a function of the record and the unzipped field;
* `TurnStep`, `ClearStep`, `JoinStep`: for `6 ≤ K` there is one chord, it avoids the slit, and the completed curve is simple.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit Open62_5)
open IGBlueprint.Lib.N62_2Fin (Hyd Pl)
open IGBlueprint.Lib.N27_1Fin (Reads Bk)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm)
open IGBlueprint.Lib.N59_2Fin (hf)

/-- The statement of 62.1, the only input. -/
def Open62_1 : Prop := IGBlueprint.Lib.Stm.n62_1

/-! ### The seam -/

/-- The point `p` is a seam of the curve `c` between the corners `l` and `r`. -/
def SeamOf (c : Curve) (l r p : ℝ) : Prop :=
  p ∈ Ioo l r ∧ ∀ s : Side, ((linePiece p (s.select l r)).map c.hydroChart).suffixOf c ∧
    InjOn c.hydroChart (realPt '' uIoo p (s.select l r))

theorem atSeam_iff (a : Arrival) (p : ℝ) : a.atSeam p ↔ SeamOf a.stem a.corners.1 a.corners.2 p := Iff.rfl

/-- The open bank between the seam and the corner `s`. The western one runs along the right bank of the ray. -/
def bankOf (l r p : ℝ) (s : Side) : Set ℝ := s.select (Ioo l p) (Ioo p r)

/-- Near every point of the bank `s` the chart is read on one bank of a past of the ray. -/
def Banked (z : ℂ) (γ : Ray) (c : Curve) (l r p : ℝ) : Prop :=
  ∀ s : Side, ∀ t ∈ bankOf l r p s, ∃ q : ℚ, Ray.live (around hWin z) γ q ∧ ∀ e : PlaneRay, N29_7Fin.Fine e → Reads hWin z γ e q →
    ∃ a b gL ζ Z, t ∈ Ioo a b ∧ Ioo a b ⊆ bankOf l r p s ∧ Frm (hf c) z e q a b gL ζ Z ∧ ∀ t ∈ Ioo a b, Z t ∈ Bk s.opp e q

/-- **The seam.** -/
def SeamStep : Prop :=
  ∀ (z : ℂ) (γ : Ray) (c : Curve) (x l r : ℝ), Hyd z γ c x l r → Pl z γ →
    ∃ p, SeamOf c l r p ∧ Banked z γ c l r p ∧ ∀ p', SeamOf c l r p' → p' = p

/-! ### The field -/

/-- The landing point of a curve. -/
def endOf (A : Curve) : ℝ := (value A.finish).re

/-- `Arrival.corners`, from the stem. -/
def cornersC (A : Curve) : ℝ × ℝ :=
  Classical.epsilon fun p : ℝ × ℝ => p.1 < p.2 ∧ A.halfCut.hydro 1 (A.halfCut.cap 1) A.hydroChart ∧
    {v : ℝ | A.hydroChart (realPt v) = realPt (endOf A)} = {p.1,p.2} ∧
    BijOn (fun v => (value (A.hydroChart (realPt v))).re) (Iio p.1) (Iio (endOf A)) ∧
    BijOn (fun v => (value (A.hydroChart (realPt v))).re) (Ioi p.2) (Ioi (endOf A))

/-- `Arrival.slitData`, from the record. -/
def slitC (k θ : ℝ) (b : Steps) (r : Curve × ℤ × ℝ) : Steps :=
  ⟨fun t => if t < (cornersC r.1).1 ∨ (cornersC r.1).2 < t then
      (b.withHeight (θ*chi k)).value (value (r.1.hydroChart (realPt t))).re
    else arriveHeight k r.2.1 (if t < r.2.2 then .left else .right),
   insert (cornersC r.1).1 (insert r.2.2 (insert (cornersC r.1).2
     ((b.withHeight (θ*chi k)).changes.image fun v => Classical.epsilon fun t : ℝ => r.1.hydroChart (realPt t) = realPt v)))⟩

theorem slitData_eq (a : Arrival) : a.slitData = slitC a.k a.θ a.b a.record := rfl

/-- What holds at almost every regular landing. -/
structure Known (a : Arrival) : Prop where
  law : a.jumpLaw
  seam : a.atSeam a.seam
  slit : Slit a.stem a.z a.x a.port a.seam

/-- **The field in the slit, given the record.** For `k = 2` the two banks have the same height, and the seam is not read from the field. -/
def LawStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → k ≠ 2 → b.valid → z ∈ H →
    let A := fun h => (⟨k,θ,b,z,h⟩ : Arrival)
    let P := b.law.restrict {h | (A h).regularHit}
    (∀ᵐ h ∂b.law, (A h).regularHit → Known (A h)) →
      NullMeasurableSet {h | (A h).regularHit} b.law ∧ Given P (fun h => (A h).record) (fun h => (A h).unzipped) (fun r => (slitC k θ b r).law)

/-- The field `f` of the slit seen from the corner `s`. -/
def viewOf (a : Arrival) (s : Side) (f : HField) : HField :=
  let f' := moveField hWin (a.port s) 0 f
  s.select (N43_3Fin.flip f') f'

/-- The field of the chord `j`, from the field `f` of the slit. -/
def layerOf (a : Arrival) (j : ℕ) (f : HField) : HField :=
  let f' := shift (viewOf a a.chosen f) (a.tilt j)
  if j < a.turns then targetField a.k (-a.width) f' else f'

theorem viewed_eq (a : Arrival) (s : Side) : N62_7Fin.viewed N43_3Fin.flip a s = viewOf a s a.unzipped := rfl
theorem layer_eq (a : Arrival) (j : ℕ) : N62_7Fin.layer N43_3Fin.flip a j = layerOf a j a.unzipped := rfl

/-- **The laws of the views and of the layers.** -/
def ViewStep : Prop :=
  ∀ a : Arrival, flowing a.k → a.b.valid → Slit a.stem a.z a.x a.port a.seam →
    (∀ s, HasLawOn a.slitData.law (viewOf a s) (a.viewedData s).law) ∧
      ∀ j, HasLawOn a.slitData.law (layerOf a j) ((a.word j).field a.k)

/-! ### The chords -/

/-- An arrival of 62.5 in the return range. -/
structure InRange (K : ℝ) (w : Word) (θ : ℝ) (a : Arrival) : Prop where
  hK : narrow K
  range : w.returnRange K
  angle : θ ∈ Icc (π/2) (3*π/2)
  k : a.k = dual K
  θ : a.θ = θ-π
  b : a.b = w.outerSteps K
  off : a.x ∉ a.b.changes

/-- **The words of the chords are legal.** -/
def LegalStep : Prop :=
  ∀ (K : ℝ) (w : Word) (θ : ℝ) (a : Arrival), InRange K w θ a → Known a → ∀ j ≤ a.turns, (a.word j).legal

/-- The copy in the slit of a chord `c`. -/
def copyOf (a : Arrival) (j : ℕ) (c : Curve) : Curve :=
  (if j < a.turns then c.map (targetMap (-a.width)) else c).map (a.place a.chosen)

/-- The completed curve, from the chords. -/
def completeOf (a : Arrival) (C : ℕ → Curve) : Curve :=
  ((List.range (a.turns+1)).map fun j => copyOf a j (C j)).foldl Curve.join a.stem

theorem copy_eq (a : Arrival) (j : ℕ) : N62_7Fin.copy N43_3Fin.flip N47_2Fin.jointGraph a j =
    copyOf a j (N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph a j) := rfl

theorem completed_eq (a : Arrival) : N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph a =
    completeOf a (N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph a) := rfl

/-- The chord `c` runs from `0` to the pole in the closed half-plane. -/
def Ends (c : Curve) : Prop := c.start = pt 0 ∧ c.finish = pole ∧ c.trace ⊆ closure half

/-- **The end points.** -/
def EndsStep : Prop :=
  ∀ (a : Arrival) (C : ℕ → Curve), Slit a.stem a.z a.x a.port a.seam → (∀ j ≤ a.turns, Ends (C j)) →
    (∀ j ≤ a.turns, (copyOf a j (C j)).start = realPt a.x ∧ (copyOf a j (C j)).finish = if j < a.turns then realPt a.x else pole) ∧
      (completeOf a C).start = pt a.z ∧ (completeOf a C).finish = pole

/-- **The completed curve is a function of the record and the field.** -/
def RecoverStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (P : Measure HField) (h : HField → HField), IsFiniteMeasure P → flowing k → b.valid →
    let A := fun g => (⟨k,θ,b,z,h g⟩ : Arrival)
    AEMeasurable (fun g => (A g).record) P → AEMeasurable (fun g => (A g).unzipped) P →
      (∀ᵐ g ∂P, Slit (A g).stem z (A g).x (A g).port (A g).seam ∧
        ∀ j ≤ (A g).turns, Ends (N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph (A g) j)) →
        Recovers P (fun g => ((A g).record,(A g).unzipped)) (fun g => N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph (A g))

/-- **One chord for `6 ≤ K`.** -/
def TurnStep : Prop :=
  ∀ (K : ℝ) (w : Word) (θ : ℝ) (a : Arrival), InRange K w θ a → Known a → 6 ≤ K → a.turns = 0

/-- The chord avoids the slit, seen from the chosen corner. -/
def Clear (a : Arrival) (c : Curve) : Prop := ∀ x ∈ Ico (-a.width) 0, realPt x ∉ c.trace

/-- **The chord avoids the slit** for `6 ≤ K`. -/
def ClearStep : Prop :=
  ∀ (K : ℝ) (w : Word) (θ : ℝ) (a : Arrival), InRange K w θ a → Known a → 6 ≤ K → ∀ᵐ c ∂chordal a.k (a.word 0), Clear a c

/-- **The completed curve is simple** when there is one chord, which avoids the slit. -/
def JoinStep : Prop :=
  ∀ (a : Arrival) (c : Curve), Slit a.stem a.z a.x a.port a.seam → a.stem.Simple → Ends c → c.Simple → Clear a c →
    (a.stem.join (c.map (a.place a.chosen))).Simple

end IGBlueprint.Lib.N62_5Fin
