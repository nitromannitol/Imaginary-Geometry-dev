import IGBlueprint.Lib.N47_2FinFilLaw
import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N8_1FinGiv

/-!
# Node 47.2, FillStep

`tip_unholed`: the chord from the tip has no hole which is closed off from the real line, by node 42.2 (given the word its law is the
chord of a legal word) and `chord_unholed`. `fillStep_of_walk`: the two walks lie on the chord (`WalkStep`), so it fills their gaps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word}

/-- **The holes of the chord from the tip are open to the real line.** -/
theorem tip_unholed (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) {d : Candidate} (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Fil.Unholed ((tipChord (d.slit K w g) K).map exchange) := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hu : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨-, h1, h2⟩ := h42 K w disc _ _ d.e (roundIn Complex.I) d.x d.plan (by linarith) hw.1 (strip_roundIn hu) hd.1 hd.2.1
    (fun _ => hw) hd.2.2.1 hd.2.2.2
  refine ae_imp_of_ae_restrict ?_
  have hS : MeasurableSet {c : Curve | Fil.Unholed (c.map exchange)} :=
    (N61_1.measurable_cmap N17_2Rev.continuous_exchange) Fil.measurable_unholed
  refine N8_1Fin.ae_of_given h2 (E := {z | Fil.Unholed (z.2.1.map exchange)}) (hS.preimage (measurable_fst.comp measurable_snd)) ?_
  filter_upwards [h1] with g h3
  have h4 := Fil.chord_unholed hK h3.1
  rw [← N15_6.paired_fst hK0 h3.1.1] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- **FillStep from WalkStep.** -/
theorem fillStep_of_walk (hW : WalkStep) : FillStep := by
  intro h42 K w d hK hw hd
  filter_upwards [tip_unholed h42 hK hw hd, hW h42 K w d (by linarith) hw hd] with g h1 h2 ha
  obtain ⟨-, -, h3⟩ := h2 ha
  intro Z C hC
  obtain ⟨V, hV, hU⟩ := hC.2.1
  have hVo : IsOpen V := InteractingSLE.Theorem14.GW4Reg.isOpen_of_mem_betweenComponents
    (N9_8.isClosed_finiteTrace _) (N9_8.isClosed_finiteTrace _) hV
  have hVH : V ⊆ H := by
    obtain ⟨z, -, -, -, rfl⟩ := hV
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine Fil.fill_of_unholed (h1 ha) h3.2.2.2.2.2.2.2.2.1.1 h3.2.2.2.2.2.2.2.2.2.1.1 hC (hU ▸ image_mono hVH) ?_
  rw [hU]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo

end IGBlueprint.Lib.N47_2Fin
