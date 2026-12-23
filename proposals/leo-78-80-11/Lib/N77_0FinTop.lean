import IGBlueprint.Lib.N77_0FinFive
import IGBlueprint.Lib.N77_0FinCon
import IGBlueprint.Lib.N77_0FinPcc
import IGBlueprint.Lib.N77_0Canon
import IGBlueprint.Lib.N77_1FinCanon
import IGBlueprint.Lib.N81_3Fin

/-!
# Node 77.0

`n77_0_of_ends`: the exact text of the node from 81.2 and from `PairEnds`, the existence of the winding limits of both curves of the canonical pair, with the inner limit `β`.
`pairEnds_of`: `PairEnds` is clauses 1 and 5 of 81.1. `n77_0_of_nodes`: the node from 81.1 and 81.2 in their frozen words. 77.5 and 81.3 are proved.

81.2 alone is not enough: it starts from `fixedEnds p j P`, and the third clause of 77.0 asks to prove `fixedEnds` for the canonical pair, with the limit at infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_0Fin

open IGBlueprint

/-- The text of node 77.0. -/
def Stm77_0 : Prop := ∀ (p : PairParameters) (_ : p.good),
    (∀ j P Q, fixedEnds p j P → fixedEnds p j Q → P = Q) ∧
    (∀ j P, fixedEnds p j P →
      j.1 = j.2 ∧ P = canonicalPair p j.1 ∧
      (∀ a > 0, P.map (fun x => (x.1.map (dilation a),x.2.map (dilation a))) = P) ∧
      ∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
    (∀ β, fixedEnds p (β,β) (canonicalPair p β))

/-- The text of node 81.1. -/
def Stm81_1 : Prop := ∀ (p : PairParameters) (_ : p.good) (P : Measure DirectedPair)
    (_ : OrderedResampling p P),
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧
        windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

/-- The text of node 81.2. -/
def Stm81_2 : Prop := ∀ (p : PairParameters) (_ : p.good) (j : ℝ × ℝ) (P : Measure DirectedPair)
    (_ : fixedEnds p j P),
    ∃ N : ℕ, ∃ E : ℕ → Set DirectedPair,
      Monotone E ∧ (∀ n, MeasurableSet (E n)) ∧ P (⋃ n, E n)ᶜ = 0 ∧
      ∀ n ≥ N, ∀ m ≥ n,
        ((P.restrict (E n)).map (tailStubObservation m ∘ Prod.fst)) ≪
          stubReference p j (-(m : ℝ)) (-(m : ℝ))

/-- The canonical pair has the two resampling rules. -/
theorem resample : N77_0.Resample := fun p hp β => N77_1Fin.resample p hp β

/-- The last clause of 81.3. -/
theorem tail_trivial : QConst.T81_3 := fun p hp j => (N81_3Fin.corrected p hp j).2.2

/-- A common variable is constant. -/
theorem constant (h812 : Stm81_2) : N77_0.Constant :=
  QConst.constant_of h812 tail_trivial n77_5_top (QConst.pieces_of Root775.rayWords)

/-- **Node 77.0** from 81.2 and the winding limits of the canonical pair. -/
theorem n77_0_of_ends (hE : N77_0.PairEnds) (h812 : Stm81_2) : Stm77_0 := fun p hp =>
  N77_0.n77_0_of (N77_0.canon_of resample N77_1Fin.fst_law hE) N77_0.dil_holds (constant h812) p hp

/-- The winding limits of the canonical pair, from clauses 1 and 5 of 81.1. -/
theorem pairEnds_of (h811 : Stm81_1) : N77_0.PairEnds := fun p hp β => by
  obtain ⟨h1, -, -, -, h5, -⟩ := h811 p hp _ (resample p hp β)
  filter_upwards [h1, h5 β] with x hx hβ
  exact ⟨(windingStats p x.1).2, hβ ▸ hx.1, hβ ▸ hx.2.1⟩

/-- **Node 77.0** from 81.1 and 81.2. -/
theorem n77_0_of_nodes (h811 : Stm81_1) (h812 : Stm81_2) : Stm77_0 := n77_0_of_ends (pairEnds_of h811) h812

end IGBlueprint.Lib.N77_0Fin
