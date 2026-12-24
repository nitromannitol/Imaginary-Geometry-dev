import IGBlueprint.Lib.N69JoinSpl
import IGBlueprint.Lib.N69_3Fin
import IGBlueprint.Lib.N69_1Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.S25Interior
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S42First
import IGBlueprint.S47Radial
import IGBlueprint.S57Rooted
import IGBlueprint.S62Witness
import IGBlueprint.S63Graphs
import IGBlueprint.S65Original
import IGBlueprint.S66Proper

/-!
# Nodes 69.2, 69.3, 69.4 and 70.1 from the one step `BankStep`

The four theorems have the text of `S69Copies.lean` and `S70Range.lean`. The only hypothesis besides those of the nodes is `N69_2Fin.BankStep`; all other inputs are
the proved nodes of the shared main (`inps`, 42.2, 62.6, 66.3, 35.3; 69.1 is built again from its proof, so that `S69Copies` is not imported).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69Join

open IGBlueprint

/-- The inputs of 68.1, all proved. -/
theorem inps : N68_1Fin.Inps :=
  ⟨n35_3, n47_2, N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3, n63_7, n25_6, N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7, n65_3⟩

/-- 62.6 in the wording of the library. -/
theorem goal62_6 : N62_6Fin.Goal62_6 := n62_6

/-- 69.1 in the wording of the library. -/
theorem node69_1 : N69_1Fin.Statement := N69_1Fin.n69_1_of n66_3 n42_2 n35_3

/-- 69.3 and 69.4 for one journey, with both extreme programs. -/
theorem realized (hB : N69_2Fin.BankStep) : N69_3Fin.Realized :=
  N69_3Fin.realized_of_bank node69_1 inps n42_2 (N69_3Fin.rule62_6_of goal62_6) hB

/-- **69.2.** -/
theorem n69_2 (hB : N69_2Fin.BankStep) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g :=
  N69_2Fin.n69_2_of_steps inps hB (N69_2Fin.gapStep_of_bank inps hB) K w u hK hw hu

/-- **69.3.** -/
theorem n69_3 (hB : N69_2Fin.BankStep) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.gates D K w u g W :=
  N69_3Fin.n69_3_of_bank node69_1 inps n42_2 goal62_6 hB D K w u hK hw hu hD

/-- **69.4.** -/
theorem n69_4 (hB : N69_2Fin.BankStep) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W :=
  N69_3Fin.n69_4_of_bank node69_1 inps n42_2 goal62_6 hB D K w u hK hw hu hD

/-- **70.1.** -/
theorem n70_1 (hB : N69_2Fin.BankStep) (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W ∧
        (∀ s, J.assemble D K u g W (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        ∀ p ∈ lowList D, J.assemble D K u g W p = W p := by
  filter_upwards [realized hB D K w u hK hw hu hD] with g hg hl
  obtain ⟨l, Ψ, α, W, -, hr, hb⟩ := hg hl
  have h := assemble_eq _ D K w u g W hr
  exact ⟨_, W, hr, fun s => (h _ (Or.inr ⟨s, rfl⟩)).trans (hb s), h⟩

end IGBlueprint.Lib.N69Join
