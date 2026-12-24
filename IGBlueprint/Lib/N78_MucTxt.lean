import IGBlueprint.Lib.N78_MuaTxt
import IGBlueprint.Lib.N77_1FinMixAna
import IGBlueprint.Lib.N61_1S

/-!
# Node 78.1, measurable leaves of `means_exist`: the parts

`HeldValueAt` is a value in a chamber or a value in a pocket (`valueAt_iff`). Parts: `ChamberAna`, `PocketAna`, `CorrAna` (three graphs are
projections of Borel sets), `FlowScale` (`flowMean` in a dilated chart) and `CrossUniq` (the strip crossing of a given path is unique).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical
open IGBlueprint.Lib.N77_1Fin (Ana)

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3

/-- `y` is the value at `x` read in a chamber: the first case of `HeldValueAt`. -/
def ChamberValueAt (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (x : ℂ) (y : ℝ) : Prop :=
  ∃ D ∈ I.disks A second, ∃ v : Word, ChamberWord p I A second D v ∧
    ∃ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) + AnnularCut.γ p * I.edgeExt w

/-- `y` is the value at `x` read in a pocket under the second path: the second case of `HeldValueAt`. -/
def PocketValueAt (p : PairParameters) (I : AnnularCut) (A : Curve) (x : ℂ) (y : ℝ) : Prop :=
  ∃ right : Bool, ∃ D : Chamber, E3.Pocket I A right D ∧
    ∃ τ : ℂ → ℝ, PocketTurn I D τ ∧
      ∃ ζ ∈ QuantumZipper.H, ∃ w : ℂ, pt w = D.chart (pt ζ) ∧ value (I.logPoint w) = x ∧
        y = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right + AnnularCut.γ p * I.edgeExt w

theorem valueAt_iff {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {x : ℂ} {y : ℝ} :
    HeldValueAt p I A second x y ↔ ChamberValueAt p I A second x y ∨ (second = false ∧ PocketValueAt p I A x y) := Iff.rfl

/-- **Open.** The values read in chambers have an analytic graph, jointly in the cut, the held path and the point. -/
def ChamberAna (p : PairParameters) : Prop := ∀ second : Bool, Ana fun z : ((AnnularCut × Curve) × ℂ) × ℝ =>
  z.1.1.1.marked ∧ HeldPath z.1.1.1 z.1.1.2 second ∧ ChamberValueAt p z.1.1.1 z.1.1.2 second z.1.2 z.2

/-- **Open.** The values read in pockets have an analytic graph. -/
def PocketAna (p : PairParameters) : Prop := Ana fun z : ((AnnularCut × Curve) × ℂ) × ℝ =>
  z.1.1.1.marked ∧ HeldPath z.1.1.1 z.1.1.2 false ∧ PocketValueAt p z.1.1.1 z.1.1.2 z.1.2 z.2

/-- The good pairs of `pair_aemeasurable`. -/
def GoodPair (I : AnnularCut) (X : DirectedPair) : Prop := I.marked ∧ I.ordered X ∧ pole ∉ X.1.trace ∧ pole ∉ X.2.trace

/-- A chamber of the first path covers `x` and the second path enters it: the first case of `cellCorr`. -/
def Entered (I : AnnularCut) (X : DirectedPair) (x : ℂ) : Prop :=
  ∃ D ∈ I.disks X.1 true, x ∈ cellDomain I D ∧ (X.2.openTrace ∩ D.U).Nonempty

/-- **Open.** Where a chamber is entered, the correction has an analytic graph. -/
def CorrAna (p : PairParameters) : Prop := Ana fun z : ((AnnularCut × DirectedPair) × ℂ) × ℝ =>
  GoodPair z.1.1.1 z.1.1.2 ∧ Entered z.1.1.1 z.1.1.2 z.1.2 ∧ cellCorr p z.1.1.1 z.1.1.2.1 true z.1.1.2.2 z.1.2 = z.2

/-- **Open.** `flowMean` does not see a dilation of the chart (for every curve, not almost surely). -/
def FlowScale : Prop := ∀ (q : ℝ) (_ : 0 < q) (_ : q < 4) (w : Word) (_ : w.ready) (c : Curve) (a : ℝ) (_ : 0 < a) (z : ℂ),
  flowMean q (N61_1.wdil a w) (c.map (dilation a)) ((a : ℂ) * z) = flowMean q w c z

/-- **Open, and not needed for the data which are used** (`N78_MucCrs.cross_one`): the strip crossing of a given path is unique for every marked cut. -/
def CrossUniq : Prop := ∀ I : AnnularCut, I.marked → ∀ (j : Bool) (F A A' : Curve), HeldCross I j F A → HeldCross I j F A' → A = A'

end IGBlueprint.Lib.N78_Muc
