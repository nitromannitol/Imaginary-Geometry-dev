import IGBlueprint.Lib.Stm34_5
import IGBlueprint.Lib.Stm48_4
import IGBlueprint.Lib.Stm34_4
import IGBlueprint.Lib.N48_4FinAsm
import IGBlueprint.Lib.N48_3FinDefs

/-!
# Node 48.4: occupied cells for the ordinary period

`dev48_4_of`: the statement from 34.4, 34.5, 48.1 and 48.3. `n48_4_gen`: from 34.4, 34.5, the measurable filling, and the first two clauses of 48.3 alone.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open34_5)

/-- What is used of 48.1 and 48.3. -/
theorem inp_of {G : ℝ → HGraph} (h1 : N48_1Fin.For48_1 G) {K : ℝ} (hK : narrow K)
    (h3 : ∀ᵐ g ∂(criticalPair K).field K, (N48_1Fin.pairG K (G K) g).projectsTo half pole (graphPath K (criticalPair K) g) ∧
      (N48_1Fin.pairG K (G K) g).times pole = {1}) : Inp K (G K) := by
  have hk := N36_2Fin.flw hK.1
  have key : ∀ L R, N36_2Fin.Two (dual K) 0 L R → N48_1Fin.realG K (G K) ∧
      N48_1Fin.lowerG K (G K) (plaw (sd (dual K))) 0 (wallData L R) (wallSection (dual K) L id) (ordinaryContour (dual K) ∘ id) := fun L R hT => by
    exact h1 K (plaw (sd (dual K))) 0 id L R hK (isProb_plaw (good hk)) hT.1 hT.2
  obtain ⟨L, R, hT, -⟩ := walls_ae hK
  exact ⟨(key L R hT).1.2.2.2.2.1.2.elim fun f hf => ⟨f, hf.1, hf.2.mono fun _ h => h.symm⟩, fun L R hT => (key L R hT).2.1,
    fun L R hT => (key L R hT).2.2.1, h3⟩

/-- **48.4 for each filling**, from 34.4, 34.5 and the first two clauses of 48.3. -/
theorem n48_4_gen (h4 : Open34_4) (h5 : Open34_5) (G : ℝ → HGraph) (hG : ∀ K, narrow K → N48_1Fin.Filled K (G K))
    (h3 : ∀ K, narrow K → ∀ᵐ g ∂(criticalPair K).field K,
      (N48_1Fin.pairG K (G K) g).projectsTo half pole (graphPath K (criticalPair K) g) ∧ (N48_1Fin.pairG K (G K) g).times pole = {1}) :
    IGBlueprint.Lib.Stm.n48_4 :=
  fun K u hK => cells_of h4 h5 hK (inp_of (N48_1Fin.n48_1_gen h4 G hG) hK (h3 K hK)) u

/-- **Node 48.4**, from 34.4, 34.5, 48.1 and 48.3. -/
theorem dev48_4_of (h34_4 : IGBlueprint.Lib.Stm.n34_4) (h34_5 : IGBlueprint.Lib.Stm.n34_5) (h48_1 : N48_1Fin.Dev48_1)
    (h48_3 : N48_3Fin.Dev48_3) : IGBlueprint.Lib.Stm.n48_4 :=
  fun K u hK => cells_of h34_4 h34_5 hK (inp_of (G := N36_2Fin.plainFill) h48_1 hK ((h48_3 K hK).1.mono fun _ h => ⟨h.1, h.2.1⟩)) u

end IGBlueprint.Lib.N48_4Fin
