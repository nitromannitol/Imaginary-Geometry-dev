import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N77_2FinDefs

/-!
# Node 77.1: the corrected statement and its steps

The two open inputs are `Fibre` (77.0) and `Ends` (81.1), with the same predicate.

* `KernelStep` (A): the canonical laws are a probability kernel in the parameter.
* `PairStep` (B, one parameter): each canonical law has the two conditional laws.
* `MixStep` (B, mixtures): the property passes to all mixtures. This is a step of its own, because the null sets of the fibres depend on
  the parameter.
* `UniqueStep` (C): the mixture determines the mixing law.
* `HardStep` (D): from `Fibre` and `Ends`, every solution is a mixture.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_1Fin
open IGBlueprint.Lib.N77_2Fin

/-- **The corrected statement of 77.1.** -/
def Corrected : Prop :=
  ∀ (p : PairParameters), p.good →
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling' p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)

/-- Same text as `fixedEnds`. -/
def fixedEnds' (p : PairParameters) (j : ℝ × ℝ) (P : Measure DirectedPair) :=
  OrderedResampling' p P ∧ ∀ᵐ x ∂P, x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2

/-- Same text as `n77_0`. -/
def Fibre : Prop :=
  ∀ (p : PairParameters), p.good →
    (∀ j P Q, fixedEnds' p j P → fixedEnds' p j Q → P = Q) ∧
    (∀ j P, fixedEnds' p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds' p (β,β) (canonicalPair p β))

/-- Same text as `n81_1`. -/
def Ends : Prop :=
  ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair), OrderedResampling' p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling' p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling' p.swap (P.map directedReverse)

/-! ### The steps -/

def KernelStep : Prop := ∀ (p : PairParameters), p.good → ProbKernelOn univ (canonicalPair p)

def PairStep : Prop := ∀ (p : PairParameters), p.good → ∀ β : ℝ, OrderedResampling' p (canonicalPair p β)

def MixStep : Prop :=
  ∀ (p : PairParameters), p.good → ∀ Q : ℝ → Measure DirectedPair, Measurable Q →
    (∀ β, OrderedResampling' p (Q β)) → ∀ η : Measure ℝ, IsProbabilityMeasure η → OrderedResampling' p (Measure.bind η Q)

def UniqueStep : Prop :=
  ∀ (p : PairParameters), p.good → ∀ η η' : Measure ℝ, IsProbabilityMeasure η → IsProbabilityMeasure η' →
    Measure.bind η (canonicalPair p) = Measure.bind η' (canonicalPair p) → η = η'

def HardStep : Prop :=
  ∀ (p : PairParameters), p.good → ∀ P : Measure DirectedPair, OrderedResampling' p P →
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p)

/-- The canonical laws as a measurable function of the parameter. -/
theorem meas_canonical {p : PairParameters} (h : ProbKernelOn univ (canonicalPair p)) : Measurable (canonicalPair p) := by
  obtain ⟨⟨L,hL,hLK⟩,-⟩ := h
  have : L = canonicalPair p := funext fun x => hLK (mem_univ x)
  exact this ▸ hL

/-- **The assembly.** -/
theorem assembly (hA : KernelStep) (hB : PairStep) (hM : MixStep) (hC : UniqueStep) (hD : HardStep) : Corrected := by
  intro p hp
  have hK := hA p hp
  refine ⟨hK,fun P => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨η,hη,hP⟩ := hD p hp P h
    exact ⟨η,⟨hη,hP⟩,fun η' h' => hC p hp η' η h'.1 hη (h'.2.symm.trans hP)⟩
  · rintro ⟨η,⟨hη,hP⟩,-⟩
    rw [hP]
    exact hM p hp _ (meas_canonical hK) (hB p hp) η hη

end IGBlueprint.Lib.N77_1Fin
