import IGBlueprint.Lib.N64_8FinGrw
import IGBlueprint.Lib.N64_8FinRgs
import IGBlueprint.Lib.N64_8FinBst
import IGBlueprint.Lib.N64_7FinCtx
import IGBlueprint.Lib.N66_3FinUsdTrf

/-!
# Node 64.8: the actual traversal and the capacity in the joining disk

`n64_8_of`: the statement (`N64_8Fin.Statement`), from 35.3, 47.2, the first clause of 50.2, and 63.7. The nodes
57.2, 64.4 and 64.5 are used through their proofs from these inputs. 64.6 and 64.7 are not needed: the joining disk and the order of the sides come
from `N64_6Fin.gapStep`, the injectivity of the cover on the joined band from `N66_3Fin.Inp.dbl_ae` and `N64_7Fin.Ctx`.
`n64_8_of_64_7`: the same from 35.3, 57.2, 64.5, 64.6 and 64.7 as hypotheses of their own; of 64.7 only two clauses are used (`Clauses64_7`), which do not
contain the filling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **The deterministic part**: what is used of one fusion. -/
theorem of_base {d : Fusion} (h : N64_6Fin.Base d) (hu : d.u ∈ H) (hw : N47_2Fin.Whole (Fusion.r d)) (hA : N23_1Fin.AllGen (Fusion.r d).W)
    (h0 : (Fusion.r d).W 0 = 2 * d.u.arg) (hR : Rough (Fusion.r d)) (hi : InjOn (coverIn d.u) (joined d).occupied)
    (hd : Disjoint (coverIn d.u '' (joined d).occupied) (coverIn d.u '' (joined d).rim)) :
    (∀ s, BackwardsOn (N64_6Fin.X d) (joined d s)) ∧ betweenJoins d (J d) ∧ (joined d).ordered (N64_6Fin.X d) ∧
      ∀ C F, let j := Tra.mk d C F
             j.valid → j.growth := by
  obtain ⟨-, -, -, -, j1, j2⟩ := N64_6Fin.gapStep d h
  have hb := bandStep d h
  refine ⟨j2, Classical.epsilon_spec j1.exists, hb, fun C F => growStep d C F ?_⟩
  exact { hu := hu, whole := hw, gen := hA, start := h0, rough := hR, lift := N57_2Fin.trace_eq hw hA _ h0, band := hb,
          fill := h.glue.2.2.2.2.2.2.2.1.2.2.1, inH := h.glue.2.2.2.2.2.2.2.2.1, inj := hi, off := hd }

/-- **Node 64.8, the actual traversal and the capacity in the joining disk**,. -/
theorem n64_8_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K,
      let d := fusedAt K w g u
      (∀ s, BackwardsOn (N64_6Fin.X d) (joined d s)) ∧
      betweenJoins d (J d) ∧ (joined d).ordered (N64_6Fin.X d) ∧
      ∀ C F, let j := Tra.mk d C F
             j.valid → j.growth := by
  intro K w u hK hw hu
  have hi : N66_3Fin.Inp := ⟨h35, h47, h50, h63⟩
  filter_upwards [N64_7Fin.ctx_ae h35 h47 hi.h57 h63 hi.h64 (fun K w u hK hw hu => hi.dbl_ae hK hw hu) hK hw hu, roughStep h35 K w u hK hw hu] with g c hR
  exact of_base c.base c.good.pos c.good.run.whole c.good.run.gen c.good.start hR c.fInj c.clause5

example (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h50 : N57_2Fin.Used50_2) (h63 : N63_7Fin.Goal) : Statement := n64_8_of h35 h47 h50 h63

/-- The two clauses of 64.7 which are used. -/
def Clauses64_7 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H), ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  InjOn (coverIn d.u) (joined d).occupied ∧ Disjoint (coverIn d.u '' (joined d).occupied) (coverIn d.u '' (joined d).rim)

/-- They follow from 64.7 as typed. -/
theorem clauses_of (h : Open64_7) : Clauses64_7 := fun K w u hK hw hu => (h K w u hK hw hu).mono fun _ g => ⟨g.2.2.2.1, g.2.2.2.2.1⟩

/-- They follow from 64.7 with the clause `nestedPlain` in the filling. -/
theorem clauses_of' (h : N64_7Fin.Statement) : Clauses64_7 := fun K w u hK hw hu => (h K w u hK hw hu).mono fun _ g => ⟨g.2.2.2.1, g.2.2.2.2.1⟩

/-- **Node 64.8** with 57.2, 64.5, 64.6 and 64.7 as hypotheses. -/
theorem n64_8_of_64_7 (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h645 : N64_6Fin.Open64_5) (h646 : N64_6Fin.Statement) (h647 : Clauses64_7) :
    Statement := by
  intro K w u hK hw hu
  filter_upwards [h645 K w u hK hw hu, N64_6Fin.innerGraphStep h35 h57 K w u hK hw hu, h646 K w u hK hw hu, h647 K w u hK hw hu,
    N49_5Fin.whole_ae h35 hK hw hu, roughStep h35 K w u hK hw hu] with g g1 g2 g3 g4 g5 g6
  exact of_base ⟨g1, g2.1.1, g2.1.2.1, g2.1.2.2, g3.2.1⟩ hu g5.1 g5.2.1 g5.2.2 g6 g4.1 g4.2

end IGBlueprint.Lib.N64_8Fin
