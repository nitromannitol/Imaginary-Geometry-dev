import IGBlueprint.Lib.N58_1FinDefs
import IGBlueprint.Lib.N51_1FinTreRea
import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N49_3FinRun

/-!
# Node 58.1: the assembly

`gap_ae`: the interval of the radial path in the field. `statement_of`: 58.1 from the steps, 35.3 and the steps `TreeStep` of node 51.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **The interval at the fusion**, for almost every field. -/
theorem gap_ae (h35 : Open35_3) (sM : MissStep) (sC : ClearStep) (sS : SkipStep) (sR : ReadStep) {K : ℝ} {w : Word} (hK : narrow K)
    (hw : w.branching K) {u : ℂ} (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Gap (fusedAt K w g u) := by
  obtain ⟨hm, hmap⟩ := N51_1Fin.Tre.law_rad h35 hK hw hu
  have h1 : ∀ᵐ r ∂(w.field K).map (radialTarget K w u), N49_3Fin.Run (w.circular K u) r ∧ Skip r.W (r.firstFull (w.circular K u)) := by
    rw [hmap]
    filter_upwards [N49_3Fin.ae_run hK hw hu, sC sM K w hK hw u hu] with r h1 h2 using ⟨h1, sS _ r h1 h2⟩
  filter_upwards [ae_of_ae_map hm h1] with g hg
  exact sR (fusedAt K w g u) hu hg.1 hg.2

/-- A dense list of the half-plane. -/
theorem exists_dense : ∃ z : ℕ → ℂ, denseList hWin z ∧ ∀ i, z i ∈ H := by
  have : Nonempty H := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩⟩
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq H
  refine ⟨fun i => (z i : ℂ), ⟨by rintro _ ⟨i, rfl⟩; exact (z i).2, fun x hx => ?_⟩, fun i => (z i).2⟩
  have := image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hz ⟨x, hx⟩, rfl⟩
  have e : (Subtype.val '' range z : Set ℂ) = range fun i => (z i : ℂ) := (range_comp Subtype.val z).symm
  exact e ▸ this

/-- **58.1 from the steps.** -/
theorem statement_of (sM : MissStep) (sC : ClearStep) (sS : SkipStep) (sR : ReadStep) (sL : ListStep) (sF : FaceStep)
    (sT : N51_1Fin.TreeStep) (h35 : Open35_3) : Statement := by
  intro K w e hK hw he
  have key : ∀ u ∈ H, ∀ᵐ g ∂w.field K, witnessInterval (fusedAt K w g u) e := fun u hu => by
    filter_upwards [gap_ae h35 sM sC sS sR hK hw hu, sL h35 K w e hK hw he u hu] with g h1 h2 using h2 h1
  refine ⟨key, fun hg => ?_⟩
  obtain ⟨z, hz, hzH⟩ := exists_dense
  filter_upwards [ae_all_iff.2 fun i => key (z i) (hzH i), ae_all_iff.2 fun i => sT h35 K w e hK hw hg (z i) (hzH i)] with g h1 h2 U hU
  obtain ⟨i, hi⟩ := sF _ z (fun i => Fusion.cell (fusedAt K w g (z i))) hz (fun i => (h2 i).1) (fun i => (h2 i).2.1) U hU
  exact ⟨z i, hzH i, hi, h1 i⟩

end IGBlueprint.Lib.N58_1Fin
