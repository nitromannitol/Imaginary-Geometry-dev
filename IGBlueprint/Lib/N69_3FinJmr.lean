import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N62_6FinQRe
import IGBlueprint.Lib.N63_3FinStr
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 69.3, `JunctStep`: the mirror image of a held stage

`miH`: the mirror image. **`held_mir`**: it is a held stage again. `mir_path`: its path is the mirror image of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_3Fin (turnover meas_turnover coupled_swap swap_swap)

variable {k : ℝ} {T : Type} [MeasurableSpace T] {P : Measure T}

/-- The mirror image of a held stage. -/
def miH (A : HeldStage) : HeldStage := ⟨A.w.swap, A.probes, N43_3Fin.flip A.h, N1_1.reflStage A.X⟩

theorem given_image {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω → X} {G : Ω → Y}
    {K : X → Measure Y} (h : Given P F G K) {f : Y → Z} (hf : Measurable f) : Given P F (f ∘ G) fun x => (K x).map f := by
  refine ⟨h.1, hf.comp_aemeasurable h.2.1, (Measure.measurable_map _ hf).comp_aemeasurable h.2.2.1, ?_, fun A B hA hB => ?_⟩
  · filter_upwards [h.2.2.2.1] with x hx using (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hx
  · refine (h.2.2.2.2 A (f ⁻¹' B) hA (hf hB)).trans (lintegral_congr fun x => ?_)
    rw [Measure.map_apply hf hB]

/-- The code of the mirror. -/
def swC (b : Word × (ℕ → ℝ)) : Word × (ℕ → ℝ) := (b.1.swap, b.2)

theorem swC_swC (b : Word × (ℕ → ℝ)) : swC (swC b) = b := by unfold swC; rw [swap_swap]

theorem swC_emb : MeasurableEmbedding swC := by
  have h : Measurable swC := (N63_3Fin.meas_swap.comp measurable_fst).prodMk measurable_snd
  exact (⟨⟨swC, swC, swC_swC, swC_swC⟩, h, h⟩ : (Word × (ℕ → ℝ)) ≃ᵐ (Word × (ℕ → ℝ))).measurableEmbedding

theorem held_mir (hk : 0 < k) {A : T → HeldStage} (h : heldLaw k P A) : heldLaw k P fun x => miH (A x) := by
  obtain ⟨κ, h1, h2⟩ := h
  have h3 := N62_6Fin.given_code (given_image h1 meas_turnover) swC_emb (K' := fun b => (κ (swC b)).map turnover) fun x => by show (κ (swC (swC x))).map turnover = _; rw [swC_swC]
  refine ⟨_, h3, ?_⟩
  have e : P.map (fun x => ((miH (A x)).w, (miH (A x)).probes)) = (P.map fun x => ((A x).w, (A x).probes)).map swC :=
    (AEMeasurable.map_map_of_aemeasurable swC_emb.measurable.aemeasurable h1.1).symm
  rw [e, swC_emb.ae_map_iff]
  filter_upwards [h2] with b hb
  refine ⟨N5_4.swap_ready _ hb.1, ?_⟩
  show (κ (swC (swC b))).map turnover ≪ coupled k b.1.swap
  rw [swC_swC, ← coupled_swap hk hb.1.1]
  exact hb.2.map meas_turnover

/-- **The path of the mirror image.** -/
theorem mir_path (hk : 0 < k) {A : T → HeldStage} (h : heldLaw k P A) : ∀ᵐ x ∂P, (miH (A x)).X.path = (A x).X.path.map mirror ∧ (miH (A x)).X.life = (A x).X.life := by
  obtain ⟨κ, h1, h2⟩ := h
  have hB : MeasurableSet {p : Stage × HField | p.1 ∈ PathMeasurable.good}ᶜ := (measurable_fst PathMeasurable.measurableSet_good).compl
  have h3 := h1.2.2.2.2 univ _ MeasurableSet.univ hB
  have h4 : ∀ᵐ x ∂P, κ ((A x).w, (A x).probes) {p : Stage × HField | p.1 ∈ PathMeasurable.good}ᶜ = 0 := by
    filter_upwards [ae_of_ae_map h1.1 h2] with x hx
    refine hx.2 ?_
    exact ae_iff.1 ((N4_1.ae_good2 hk hx.1.1).mono fun p hp => hp.1)
  rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae h4, lintegral_zero] at h3
  have h5 : ∀ᵐ x ∂P, (A x).X ∈ PathMeasurable.good := by
    refine ae_iff.2 ?_
    convert h3 using 2
    ext x; simp
  filter_upwards [h5] with x hx
  exact ⟨by show (N1_1.reflStage (A x).X).path = _; rw [N1_1.path_refl hx, N1_1.map_eq_cmap N1_1.iso_mirror], rfl⟩

end IGBlueprint.Lib.N69_3Fin
