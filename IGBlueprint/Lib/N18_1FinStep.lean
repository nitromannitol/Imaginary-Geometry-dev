import IGBlueprint.Lib.N18_1FinDefs
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Node 18.1: the later steps, as propositions

* `MeanFlip K`: the change of the conditional mean of the critical counterflow under reversal;
* `CritCoupling`: the strip coupling of the critical counterflow from `MeanLimit` and `MeanFlip`;
* `SideProb`: the side probabilities from a strip coupling;
* `Big g`: a simple chord in the half-plane with large ends, and its path `gPath g`;
  `BigApprox`, `BigStage`, `BigFlip`: approximation of a path by such chords, their stages, reversal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N7_1F (J)
open IGBlueprint.Lib.StrongMarkov (GoodSt)

open Classical in
/-- **The change of the mean under reversal**: for every reading `M` of the limits of the stage means
off the path, almost surely at every point off the path. -/
def MeanFlip (K : ℝ) : Prop :=
  ∀ M : Curve → ℂ → ℝ,
    (∀ᵐ a ∂stageLaw K (cw K), ∀ z ∈ offTr a.path,
      Tendsto (fun s : ℝ≥0 => N4_5W.stageMean K (cw K) a s z) (toClose a z) (𝓝 (M a.path z))) →
    ∀ᵐ c ∂chordal K (cw K), ∀ z ∈ offTr c,
      M c z - 2 * N9_5Fin.lift K z - M (changeEnds c) (J z) =
        if onLeft c (fromH z) then -2 * lp K else 2 * lp K

/-- **The coupling of the critical counterflow** with its two strip fields. -/
def CritCoupling : Prop :=
  ∀ K : ℝ, narrow K → MeanLimit K → MeanFlip K →
    HasStripCoupling K (crit K) (2 * lp (dual K) - lam (dual K)) (2 * lam (dual K)) true

/-- **The side probabilities** from a strip coupling. -/
def SideProb : Prop :=
  ∀ (q w a b : ℝ) (cf : Bool), 0 < q → (Word.adjacent w w).ordered → b ≠ 0 → HasStripCoupling q w a b cf →
    (∀ᵐ c ∂adjLaw q w w, halfChord c) →
    (∀ z ∈ points Vstrip, ∀ᵐ c ∂adjLaw q w w, pt (stripToH z) ∉ c.trace) →
    ∀ z ∈ points Vstrip, (adjLaw q w w).real {c | onLeft c z} = 1 / 2 + a / b * z.re

/-- A simple chord of the half-plane which is high near both ends. -/
structure Big (g : ℝ≥0 → ℂ) : Prop where
  cont : Continuous g
  inj : Function.Injective g
  zero : g 0 = 0
  pos : ∀ t, 0 < t → 0 < (g t).im
  lim : Tendsto (fun t => ‖g t‖) atTop atTop
  top : ∀ R : ℝ, ∃ t, R ≤ (g t).im
  bot : ∀ R : ℝ, ∃ t, 0 < t ∧ R ≤ (J (g t)).im

/-- The path of a function on the half-line which tends to infinity. -/
def gPath (g : ℝ≥0 → ℂ) : Curve := Stage.path { W := fun _ => 0, V := fun _ _ _ => 0, life := ⊤, η := g }

/-- Big chords approximate the path of every good stage. -/
def BigApprox : Prop := ∀ a ∈ GoodSt, ∀ ε : ℝ, 0 < ε → ∃ g, Big g ∧ (gPath g).fd a.path < ε

/-- A big chord is the path of a stage of infinite lifetime, without marks. -/
def BigStage : Prop := ∀ g, Big g → ∃ b ∈ GoodSt, b.toDrive.frozen Word.bare ∧ Function.Injective b.η ∧
  (∀ t, 0 < t → 0 < (b.η t).im) ∧ b.path = gPath g

/-- The reversal of a big chord is a big chord; big chords are middle chords. -/
def BigFlip : Prop := ∀ g, Big g → Middle (gPath g) ∧ ∃ g', Big g' ∧ gPath g' = changeEnds (gPath g)

end IGBlueprint.Lib.N18_1Fin
