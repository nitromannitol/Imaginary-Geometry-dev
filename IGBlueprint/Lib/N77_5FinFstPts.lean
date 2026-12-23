import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N77_1FinMixRel

/-!
# Node 77.5, support of the first path given the second one: the steps

Fix the second path `Y`. In the lenses between the held lift of `Y` and its next translate the first path `X` runs along independent chords
(`ch`). The retained data of `X` are not touched if the chord of finitely many lenses is drawn anew between two cuts which lie strictly after the
first tip and strictly before the second one. The cuts are the first hit and the last hit of rational closed disks (`Disc`), so there are only
countably many rules and nothing has to be known about the time of a capacity level.

* `CutMeasStep`: the cuts are measurable.
* `ChordStep` (from 77.3): given the two end pieces of a chord, its law charges the neighbourhoods of every simple chord with the same end pieces.
* `RerouteStep` (topology of the half-plane): a simple chord `Z'` with the same head and the same tail as `Z` is close to one which leaves `Z` only
  after a cut that lies strictly behind the head, and comes back before a cut that lies strictly in front of the tail.
* `LensStep` (topology): the pieces in the lenses of a curve `X'` which keeps the stubs of `X`.
* `KeepStep` (topology): a change between the cuts does not change the retained data.
* `ResampleStep` (measure theory): redrawing finitely many of the chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_1Fin

/-- The retained data of one pair. -/
abbrev Data := Curve × Curve × ℤ

/-- The outer stub, from its tip to infinity. -/
def outS (w : Data) : Curve := invertedReverse w.2.1

/-- The pair `(X, Y)` keeps the stubs, without the clauses which are not needed. -/
def Keep (w : Data) (X Y : Curve) : Prop :=
  w.1.Prefix X ∧ (outS w).rev.Prefix X.rev ∧ w.1.finish ∉ Y.trace ∧ (outS w).start ∉ Y.trace ∧ Ordered (X, Y)

/-! ### Cuts of a chord at rational disks -/

/-- Centre `(x, y)` and radius `r` of a closed rational disk in the open half-plane. -/
abbrev Disc := {z : ℚ × ℚ × ℚ // 0 < z.2.2 ∧ z.2.2 < z.2.1}

def Disc.set (d : Disc) : Region := pt '' Metric.closedBall (⟨d.1.1, d.1.2.1⟩ : ℂ) d.1.2.2

/-- The last time in `A`. -/
def lastT (Z : Curve) (A : Region) : ℝ := sSup {t ∈ unitInterval | Z.run t ∈ A}

/-- The curve visits both disks, and the first hit of the first one is before the last hit of the second one. -/
def isCut (c : Disc × Disc) (Z : Curve) : Prop :=
  (Z.trace ∩ c.1.set).Nonempty ∧ (Z.trace ∩ c.2.set).Nonempty ∧ Z.firstTime c.1.set < lastT Z c.2.set

/-- The two end pieces, both in the direction of the curve. -/
def ends (c : Disc × Disc) (Z : Curve) : Curve × Curve :=
  (Z.part 0 (Z.firstTime c.1.set), Z.part (lastT Z c.2.set) 1)

def Chord (Z : Curve) : Prop := Z.Simple ∧ IsChord half (pt 0) pole Z

/-- The interior times are dense. -/
def Free (Z : Curve) : Prop := ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Ioo u v, Z.run t ∈ half

/-- `Z'` has the head of `Z` up to the interior time `u`. For `u = 0` no condition. -/
def sameHead (Z Z' : Curve) (u : ℝ) : Prop :=
  u = 0 ∨ u ∈ Ioo (0 : ℝ) 1 ∧ Z.run u ∈ half ∧ ∃ u' ∈ unitInterval, Z'.part 0 u' = Z.part 0 u

/-- `Z'` has the tail of `Z` from the interior time `v` on. For `v = 1` no condition. -/
def sameTail (Z Z' : Curve) (v : ℝ) : Prop :=
  v = 1 ∨ v ∈ Ioo (0 : ℝ) 1 ∧ Z.run v ∈ half ∧ ∃ v' ∈ unitInterval, Z'.part v' 1 = Z.part v 1

/-! ### The chords of the first path in the lenses of the second one -/

/-- The piece of the first path in the lens `l`, in its chart. -/
def ch (Y : Curve) (l : Lens) (X : Curve) : Curve := l.traversal (relativeLift (heldLift Y) X).packedLine

/-- One scaled lens for each component of the gap over `Y`. -/
structure Fam (Y : Curve) {ι : Type} (L : ι → Lens) : Prop where
  inc : ∀ i, (L i).incident (heldLift Y) ((heldLift Y).translate 1) ∧ (L i).scaled
  inj : Function.Injective fun i => (L i).dom
  all : ∀ U, IsComp ((heldLift Y).gapRegion ((heldLift Y).translate 1)) U → ∃ i, points (L i).dom = U

/-- On the times from `σ` to `ρ` the interior points of the chord `Z` of the lens `l` are not on the stubs `w`. -/
def offStubs (l : Lens) (w : Data) (Z : Curve) (σ ρ : ℝ) : Prop :=
  Disjoint ((fun x => expPacked (l.chart x)) '' (Z.run '' Icc σ ρ ∩ half)) (w.1.trace ∪ (outS w).trace)

/-- What is known of almost every first path. -/
structure Nice (X Y : Curve) : Prop where
  ord : Ordered (X, Y)
  geo : stubGeometry X
  geo' : stubGeometry (invertedReverse X)

/-! ### The steps -/

/-- The cuts are measurable. -/
def CutMeasStep : Prop := ∀ c : Disc × Disc, MeasurableSet {Z | isCut c Z} ∧ Measurable (ends c)

/-- Given its two end pieces, the chord charges the neighbourhoods of all simple chords with these end pieces. -/
def ChordStep : Prop :=
  ∀ q l r : ℝ, q ∈ Ioo 0 4 → -2 < l → -2 < r → ∀ c : Disc × Disc,
    Conditional ((chordal q (.adjacent l r)).restrict {Z | isCut c Z}) (ends c) id fun z M =>
      ∀ Z, Chord Z → isCut c Z → ends c Z = z → supportAt M Z

/-- A chord with the head and the tail of `Z` is close to one which follows `Z` a little longer at both ends. -/
def RerouteStep : Prop :=
  ∀ Z Z' : Curve, Chord Z → Chord Z' → Free Z → ∀ u v : ℝ, u < v → sameHead Z Z' u → sameTail Z Z' v → ∀ ε > 0,
    ∃ c : Disc × Disc, isCut c Z ∧ u < Z.firstTime c.1.set ∧ lastT Z c.2.set < v ∧
      ∃ Z₁ : Curve, Chord Z₁ ∧ isCut c Z₁ ∧ ends c Z₁ = ends c Z ∧ Z'.fd Z₁ < ε

/-- The chords of a curve `X'` which keeps the stubs of `X`: finitely many lenses `F` between the two tips, and equal chords or small lenses
outside `F`. -/
def LensStep : Prop :=
  ∀ (Y : Curve) (ι : Type) [Countable ι] (L : ι → Lens), Fam Y L → ∀ (X X' : Curve) (s t : ℝ), Nice X Y → singleEnds X s t →
    Keep (retainedPair X s t) X' Y → ∀ ε > 0, ∃ (F : Finset ι) (η : ℝ) (u v : ι → ℝ), 0 < η ∧
      (∀ i ∈ F, Chord (ch Y (L i) X) ∧ Chord (ch Y (L i) X') ∧ Free (ch Y (L i) X) ∧ u i < v i ∧
        sameHead (ch Y (L i) X) (ch Y (L i) X') (u i) ∧ sameTail (ch Y (L i) X) (ch Y (L i) X') (v i) ∧
        ∀ σ ρ, u i < σ → σ ≤ ρ → ρ < v i → offStubs (L i) (retainedPair X s t) (ch Y (L i) X) σ ρ) ∧
      ∀ X₁, Ordered (X₁, Y) → (∀ i ∉ F, ch Y (L i) X₁ = ch Y (L i) X) → (∀ i ∈ F, (ch Y (L i) X').fd (ch Y (L i) X₁) < η) →
        X'.fd X₁ < ε

/-- A change of the chords between cuts off the stubs keeps the retained data. -/
def KeepStep : Prop :=
  ∀ (Y : Curve) (ι : Type) [Countable ι] (L : ι → Lens), Fam Y L → ∀ (X X₁ : Curve) (s t : ℝ), Nice X Y → Nice X₁ Y → singleEnds X s t →
    (retainedPair X s t).1.finish ∉ Y.trace → (outS (retainedPair X s t)).start ∉ Y.trace →
    ∀ (F : Finset ι) (c : ι → Disc × Disc), (∀ i ∉ F, ch Y (L i) X₁ = ch Y (L i) X) →
      (∀ i ∈ F, isCut (c i) (ch Y (L i) X) ∧ isCut (c i) (ch Y (L i) X₁) ∧ ends (c i) (ch Y (L i) X₁) = ends (c i) (ch Y (L i) X) ∧
        offStubs (L i) (retainedPair X s t) (ch Y (L i) X) ((ch Y (L i) X).firstTime (c i).1.set) (lastT (ch Y (L i) X) (c i).2.set)) →
      singleEnds X₁ s t ∧ retainedPair X₁ s t = retainedPair X s t

/-- Independent variables `z i` with the law `ν`. Outside a null set of `X`: finitely many of them can be drawn anew between their cuts, near
given admissible values `Z i`, with all other variables and all end pieces kept and with a result `X₁` outside a given null set. -/
def ResampleStep : Prop :=
  ∀ (μ : Measure Curve) [IsProbabilityMeasure μ] (ι : Type) [Countable ι] (z : ι → Curve → Curve) (ν : Measure Curve),
    (∀ i, HasLawOn μ (z i) ν) → (∀ (n : ℕ) (k : Fin n → ι), Function.Injective k → iIndepFun (fun j => z (k j)) μ) →
    ∀ (C : Type) [Countable C] (E : C → Set Curve) (g : C → Curve → Curve × Curve) (A : Set Curve),
      (∀ c, MeasurableSet (E c) ∧ Measurable (g c)) →
      (∀ c, Conditional (ν.restrict (E c)) (g c) id fun w M => ∀ Z ∈ A, Z ∈ E c → g c Z = w → supportAt M Z) →
      ∀ N : Set Curve, μ N = 0 → ∀ᵐ X ∂μ, ∀ (F : Finset ι) (c : ι → C) (Z : ι → Curve), (∀ i ∈ F, z i X ∈ E (c i)) →
        (∀ i ∈ F, Z i ∈ A ∧ Z i ∈ E (c i) ∧ g (c i) (Z i) = g (c i) (z i X)) → ∀ η > 0,
          ∃ X₁ ∉ N, (∀ i ∉ F, z i X₁ = z i X) ∧
            ∀ i ∈ F, z i X₁ ∈ E (c i) ∧ g (c i) (z i X₁) = g (c i) (z i X) ∧ (Z i).fd (z i X₁) < η

end IGBlueprint.Lib.N77_5FinFst
