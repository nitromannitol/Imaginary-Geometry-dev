import IGBlueprint.Lib.N64_3FinLie
import IGBlueprint.Lib.N60_1Fin

/-!
# Node 64.3: first landing from a fused disk

`n64_3_of`: 64.3 (`Statement`), from

* `h25`: their 25.6 (`N43_2Fin.R25.Repaired25_6`; proved in the other repository),
* `h35`: 35.3 (`Open35_3`),
* `h60`: their 60.1 (`N60_1Fin.Statement`),
* `h57`: their 57.2 (`N57_2Fin.Statement`); only the first stems of the banks at the root are used (`RootStem`).

`n64_3_of_stem` is the same with `RootStem`; `n64_3_of_47` has 47.2 in the place of 60.1 (`N60_1Fin.n60_1_of`).
49.2, 51.1 and 63.7 are not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)

/-- One target and one angle. -/
theorem landing_ae (h25 : R25.Repaired25_6) (h35 : Open35_3) (h60 : N60_1Fin.Statement) (hS : RootStem) {K : ℝ} {w : Word} {u : ℂ}
    (θ : ℝ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, firstLanding (fusedAt K w g u) θ := by
  have h6 : ∀ᵐ g ∂w.field K, exposedShore (fusedAt K w g u) (radialComparisons K w u) :=
    (h60 K w (fun _ => u) hK hw (by rintro _ ⟨_, rfl⟩; exact hu)).mono fun g hg => hg 0
  have h1 := N57_2Fin.avg_ae h35 hK hw hu fun s => landStep h25 K s θ hK ∅ (by simp)
  have h2 : ∀ t : Side, ∀ᵐ g ∂w.field K, (((intrinsic (fusedAt K w g u)) t).map (coverOut Complex.I)).through (frontier half) =
      (rootRay (fusedAt K w g u) (t.θ + π)).stem := fun t => N57_2Fin.avg_ae h35 hK hw hu fun s => stemStep hS K s t hK
  filter_upwards [h1, liesStep h25 h35 h60 K w θ hK hw u hu, h6, h2 .left, h2 .right, N51_1Fin.Krn.tgt_ae h35 hK hw hu]
    with g a1 a2 a3 a4 a5 a6
  obtain ⟨b1, -, b3, -⟩ := a1
  obtain ⟨c1, c2⟩ := a2
  refine ⟨b1, c1, ?_, c2, fun s hs => ?_⟩
  · obtain ⟨-, -, -, -, h7⟩ := a3
    refine h7 _ ?_
    have h8 : (rootRay (fusedAt K w g u) θ).stem.trace ⊆ closure half := b3
    have h9 : (rootRay (fusedAt K w g u) θ).stem.finish = realPt (rootRay (fusedAt K w g u) θ).x := b1.1.2.2
    have c1 : ((rootRay (fusedAt K w g u) θ).stem.map (Fusion.chart (fusedAt K w g u))).finish ∈ _ := c1
    rw [N6_4Fin.finish_map_on h8 (chartStep (fusedAt K w g u) a6.ck).1, h9] at c1
    exact c1
  · subst hs
    cases s
    · exact a4
    · exact a5

/-- **64.3** from the stems at the root. -/
theorem n64_3_of_stem (h25 : R25.Repaired25_6) (h35 : Open35_3) (h60 : N60_1Fin.Statement) (hS : RootStem) : Statement := by
  intro K w z θ hK hw hz _
  refine ae_all_iff.2 fun i => ?_
  have h := fun θ => landing_ae h25 h35 h60 hS θ hK hw (hz ⟨i, rfl⟩ : z i ∈ H)
  filter_upwards [h θ, h (Side.left.θ + π), h (Side.right.θ + π)] with g a1 a2 a3
  exact ⟨a1, fun s => by cases s; exacts [a2, a3]⟩

/-- **Node 64.3**,. -/
theorem n64_3_of (h25 : R25.Repaired25_6) (h35 : Open35_3) (h60 : N60_1Fin.Statement) (h57 : N57_2Fin.Statement) : Statement :=
  n64_3_of_stem h25 h35 h60 (rootStem_of h57)

/-- The same from 47.2 in the place of 60.1. -/
theorem n64_3_of_47 (h25 : R25.Repaired25_6) (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) : Statement :=
  n64_3_of h25 h35 (N60_1Fin.n60_1_of h35 h47) h57

end IGBlueprint.Lib.N64_3Fin
