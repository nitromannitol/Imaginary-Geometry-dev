import IGBlueprint.Lib.N78_MueGap
import IGBlueprint.Lib.N78_MhdWrd

/-!
# Node 78.1, `pair_agree_boundary`: the parts

`I` a marked cut, `X` an ordered pair of crossings. The two descriptions `pairValue p I j X`, `j` the held path, are not compared with each other. Each one is
read against the same table, which does not know which path was held (`Reads`): on the sides of BOTH paths the heights of a flow line, with the argument
of the chart that fits the secants of the path (`N79_1Rul.Rai.Fit`), on the bank `leftHeight`, on the outer edge `rightHeight`, everywhere with
`γ * edgeExt`; and the growth is at most logarithmic in every chart. Two functions with this table are equal (`N78_MueAsm.reads_unique`).

Everything here is about one pair, no law. `Bare`: no path contains a segment of the bank. Without it `HeldValueAt` has two values
(counterexample to `heldValue_unique`), so `Bare` stands in every part. `Runs`: the moving path has a run in the chambers, needed for its own
sides only. Both hold almost surely (`BareStep`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N26_2 (chartBound)

variable (p : PairParameters) (I : AnnularCut) (X : DirectedPair)

/-- No path of the pair contains a segment of the bank. -/
def Bare : Prop := ∀ (i : Bool) (y₁ y₂ : ℝ), y₁ < y₂ → ∃ y ∈ Ioo y₁ y₂, pt ((y : ℂ) * Complex.I) ∉ (pr X i).trace

/-- The strip reading of a mean without the term of the two edges. -/
def plain (V : ℂ → ℝ) (w : ℂ) : ℝ := V (look I w) - AnnularCut.γ p * I.edgeExt w

/-- **The side `e` of the path `i`**, read with the argument that fits the secants of the path. -/
def SideRead (V : ℂ → ℝ) (i : Bool) : Prop :=
  ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Bank I (pr X i) e 0 1 r f → MapsTo f (halfDisk r) (room I X) →
    Fit I (pr X i) e r f T a → Tendsto (fun w => plain p I V (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p i e))

/-- **The moving path has a run in the chambers** which it enters, for the reading in which `j` is held. Without it `flowMean` is `Word.mean` by definition and has
not the heights of a line on the moving path. This is not automatic: a simple curve without a segment of the real line may touch the line in a set of
positive length, and then its force points do not solve the Loewner equation. -/
def Runs (j : Bool) : Prop :=
  ∀ D ∈ I.disks (pr X j) (!j), canonLeave I D = D → ((pr X (!j)).openTrace ∩ D.U).Nonempty → ∀ v : Word, ChamberWord p I (pr X j) (!j) D v →
    ∃ a : Stage, IsRunOf v (cellPiece I D (pr X (!j))) a

/-- `w₀` is on no lift of the two paths. -/
def Away (w₀ : ℂ) : Prop := ∀ (i : Bool) (j : ℤ), pt (deck j w₀) ∉ (pr X i).trace

/-- **The bank**, off the marks and the paths. -/
def BankRead (V : ℂ → ℝ) : Prop :=
  ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) → Away X ((y : ℂ) * Complex.I) →
    Tendsto (plain p I V) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (I.leftHeight p y))

/-- **The outer edge**, off the changes and the paths. -/
def EdgeRead (V : ℂ → ℝ) : Prop :=
  ∀ y : ℝ, y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes → Away X ((I.modulus : ℂ) + y * Complex.I) →
    Tendsto (plain p I V) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y))

/-- **The growth**, in the charts themselves: no estimate of a harmonic measure is needed. -/
def GrowRead (V : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ H → InjOn φ H → MapsTo φ H (room I X) → ∀ r : ℝ, chartBound (fun z => V (look I (φ z))) r

/-- The table of a mean off both paths. -/
structure Reads (V : ℂ → ℝ) : Prop where
  harm : Harmonic (pairDomain (I, X)) V
  side : ∀ i, SideRead p I X V i
  bank : BankRead p I X V
  edge : EdgeRead p I X V
  grow : GrowRead I X V

/-- `T` holds for every ordered pair which has no segment of the bank, and for both descriptions. -/
def Each (T : PairParameters → AnnularCut → DirectedPair → Bool → (ℂ → ℝ) → Prop) : Prop :=
  ∀ (p : PairParameters), p.good → ∀ I : AnnularCut, I.marked → ∀ X : DirectedPair, I.ordered X → Bare X → ∀ j : Bool,
    T p I X j (pairValue p I j X)

/-! ### The open parts -/

/-- `pair_harmonic` and `pair_harmonic_second` for pairs without a segment of the bank. -/
def HarmStep : Prop := Each fun _ I X _ V => Harmonic (pairDomain (I, X)) V

/-- The sides of the held path. -/
def HeldSideStep : Prop := Each fun p I X j V => SideRead p I X V j

/-- The sides of the moving path, if it has a run in the chambers. -/
def MoveSideStep : Prop := Each fun p I X j V => Runs p I X j → SideRead p I X V (!j)

def BankStep : Prop := Each fun p I X _ V => BankRead p I X V

def EdgeStep : Prop := Each fun p I X _ V => EdgeRead p I X V

def GrowStep : Prop := Each fun _ I X _ V => GrowRead I X V

/-- Almost surely the pair is ordered in a marked cut and has no segment of the bank, and each path has a run in the chambers of the other. -/
def BareStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ),
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
    ∀ᵐ B ∂κ (z.1, z.2.2), z.1.marked ∧ z.1.ordered (pairAt j z.2.2 B) ∧ Bare (pairAt j z.2.2 B) ∧
      ∀ i : Bool, Runs p z.1 (pairAt j z.2.2 B) i

end IGBlueprint.Lib.N78_Mue
