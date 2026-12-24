import IGBlueprint.Lib.N78_MxaSym
import IGBlueprint.LensFields

/-!
# Node 78.1, the root of `means_exist`: words and the open leaves

`FieldData` is the word of the other group (`Lib/N78_1GaussKernel.lean`, team/w3, commit 627cb14e), text, name and name space unchanged.

The mean of the pair is `N78_Mxa.pairMean p Landed`: described from the first path where that path lands in its receiver, from the
second path elsewhere. `Leaves` lists what the root still takes; each field has the words of the statement it is named after.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- A domain and a mean for which the Gaussian field exists. -/
def FieldData (U : Set ℂ) (m : ℂ → ℝ) : Prop :=
  (∃ h : IsOpen U, LQGMetric.ZBAdmissible ⟨U, h⟩) ∧ Harmonic U m

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Mye

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mxa

/-! ### The means -/

def meanHeld (p : PairParameters) (G : Bool → Set Held) (j : Bool) (z : Held) : ℂ → ℝ :=
  if z ∈ G j then heldValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j) else 0

/-- The mean off both paths, by cases (`pairMean p Landed`), on the good pairs. -/
def meanPair (p : PairParameters) (GP : Set (AnnularCut × DirectedPair)) (w : AnnularCut × DirectedPair) : ℂ → ℝ :=
  if w ∈ GP then pairMean p Landed w else 0

/-- At `w`: if the flow law exists, the kernel gives it. -/
def FlowAt (p : PairParameters) (second : Bool) (K : Kernel (AnnularCut × Curve) Curve) (w : AnnularCut × Curve) : Prop :=
  w.1.marked → HeldPath w.1 w.2 second →
    (∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ FlowPart w.1 p w.2 second ν) → FlowPart w.1 p w.2 second (K w)

/-! ### The open leaves, in exact words -/

/-- The words of `held_diff`. -/
def HeldDiff : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (j : Bool),
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true →
      LocallyIntegrable (fun x =>
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) (!j) x -
        heldValue p (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing (!j)) j x)

/-- The words of `pair_success`. -/
def PairSuccess : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) → ∀ᵐ B ∂κ (z.1, z.2.2),
      z.1.marked ∧ z.1.ordered (pairAt j z.2.2 B) ∧ pole ∉ (pairAt j z.2.2 B).1.trace ∧
        pole ∉ (pairAt j z.2.2 B).2.trace

/-- The words of `goodPairs_nullMeasurable`. -/
def GoodPairsMeas : Prop := ∀ (ν : Measure (AnnularCut × DirectedPair)) [SFinite ν],
    NullMeasurableSet {w : AnnularCut × DirectedPair | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧
      pole ∉ w.2.2.trace} ν

/-- The words of `edge_chamber`. -/
def EdgeChamber : Prop := ∀ (I : AnnularCut) (hI : I.marked) (j : Bool) (F A : Curve) (hA : HeldCross I j F A) (y : ℝ)
    (hy : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I), I.logPoint w ∈ I.region \ F.trace),
    ∃ n : ℤ, ∃ D ∈ I.disks A (!j), (closure D.U ∩ I.oneEdge).Nonempty ∧ ∃ g : ℂ → ℂ,
      ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + (y - fullTurn * n : ℝ) * Complex.I),
        g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w

/-- What the root takes from outside its own files. -/
structure Leaves : Prop where
  cross : CrossLaw
  free : HeldFree
  seen : SeenSuccess
  success : PairSuccess
  diff : HeldDiff
  symm : PairSymmTests
  matched : MatchAe
  second : PairMeasurableSecond
  landed : LandedMeas
  goodPairs : GoodPairsMeas
  edge : EdgeChamber

end IGBlueprint.Lib.N78_Mye
