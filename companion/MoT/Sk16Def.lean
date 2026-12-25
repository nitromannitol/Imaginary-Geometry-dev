import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import MoT.Anc16Def
import MoT.S13C0Def
import MoT.SrfLaws

/-!
# Statements of Section 16, words

* `slitList`, `MeasList`: a list of the pieces of the slit plane which is chosen measurably from the curve.
* `SlitGeometry c d`: everything which 16.C4 says about the curve and its pieces, without lengths.
* `SlitLengths γ c d`: the cumulative length of each shore, read on the time line (part of 16.C3).
* `SlitGood γ q`: the conclusion of Lemma 16.1 for one sample.
Already there and used: `S28K1.IsCrossing`, `S28K1.ChordsIn` (28.K1), `S13C0.OnceDense` (13.C0), `IsSlitCut`, `shoreLen`,
`SlitMatches`, `ConeRealization` (Anc16Def), `ConeCompetitor` (Item15), `Conditional`, `orderedLifts` (library).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk16

/-- The outward whole-plane curve `SLE_k(W-2)` from `0` to `∞`. -/
abbrev outLaw (γ W : ℝ) : Measure Curve := wpTrace (γ ^ 2) (W - 2) 0

/-- The list of labelled pieces `E`, with the field `h` read in the charts. -/
def slitList (γ : ℝ) (h : PlaneField) (E : ℕ → Option (ℝ × Piece)) : CutData where
  idx _ := 0
  piece m := ((E m).map Prod.snd).getD default
  out m := (E m).map fun x => (x.1, chg γ hWin (localCoord x.2.F) h)

/-- **`E` lists the pieces of the plane cut along the curve, measurably in the curve**: which entries are occupied, their labels, the values of
their charts, and the fields read in the charts are random variables. -/
structure MeasList (γ W : ℝ) (E : Curve → ℕ → Option (ℝ × Piece)) : Prop where
  occupied : ∀ m, NullMeasurableSet {A | (E A m).isSome} (outLaw γ W)
  label : ∀ m, AEMeasurable (fun A => ((E A m).map Prod.fst).getD 0) (outLaw γ W)
  chart : ∀ m, ∀ z ∈ closure half, AEMeasurable (fun A => (((E A m).map Prod.snd).getD default).F z) (outLaw γ W)
  out : AEMeasurable (fun q : PlaneField × Curve => (slitList γ q.1 (E q.2)).out) ((coneField γ W).prod (outLaw γ W))
  pieces : ∀ᵐ A ∂outLaw γ W, ∀ h : PlaneField, IsSlitCut γ (h, fun _ => A) (slitList γ h (E A))

/-- **The geometry of the slit** (16.C4), for the list `d` of the pieces of the plane cut along `c`. No length occurs here. -/
structure SlitGeometry (c : Curve) (d : CutData) : Prop where
  /-- the curve is at its two ends at no other time -/
  ends : ∀ t ∈ unitInterval, (c.run t = pt 0 ↔ t = 0) ∧ (c.run t = pole ↔ t = 1)
  /-- every interval of time contains a time of a point which is visited once -/
  once : S13C0.OnceDense c
  /-- the pieces are all components, each listed once -/
  comps : ∀ U, IsComp (c.trace)ᶜ U → ∃! m, (d.out m).isSome ∧ (d.piece m).U = U
  /-- the beads have the same order on both banks, and their time intervals are disjoint -/
  apart : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m < lab d.out m' → ∀ s, (d.piece m).b s ≤ (d.piece m').a s
  /-- different beads have different labels -/
  labels : ∀ m m', (d.out m).isSome → (d.out m').isSome → lab d.out m = lab d.out m' → m = m'
  /-- the lifts exist and are simple -/
  lift : ∃ L, IsLogLift c L
  simple : ∀ L, IsLogLift c L → InjOn L (Ioo 0 1)
  /-- the contacts of adjacent lifts are the pinch pairs and their limits in the open time line -/
  contacts : ∀ L, IsLogLift c L → liftContacts L = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ closure (pinchPairs d)
  /-- "two nonadjacent translates meeting at a point force every intervening translate through it" -/
  chain : ∀ L, IsLogLift c L → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, L t' = L t + n * (2 * π * Complex.I) →
    ∀ j ≤ n, ∃ v ∈ Ioo (0 : ℝ) 1, L v = L t + j * (2 * π * Complex.I)

/-- **The cumulative length of each shore** (part of 16.C3): a homeomorphism of the open time line onto `(0,∞)`, which reads the position
`bankPos` on the bank. -/
structure SlitLengths (γ : ℝ) (d : CutData) : Prop where
  clock : ∀ s, LengthClock (shoreLen γ d s)
  pinch : ∀ m s, (d.out m).isSome → shoreLen γ d s (Iic ((d.piece m).a s)) = prefixLen γ d.out s m ∧
    shoreLen γ d s (Iic ((d.piece m).b s)) = prefixLen γ d.out s m + bankTotal γ (fieldAt d.out m) s
  read : ∀ s m x, (d.out m).isSome → 0 < x → shoreLen γ d s (Iic ((d.piece m).u s x)) = bankPos γ d.out s m x

/-- The conclusion of Lemma 16.1 for one sample. -/
def SlitGood (γ : ℝ) (q : Dec ⊤ 1) : Prop := (∃ d, IsSlitCut γ q d) ∧ ∀ d, IsSlitCut γ q d → SlitMatches γ (q.2 0) d

end MoT.Sk16
