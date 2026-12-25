import MoTWeld.AddContinuous
import MoTWeld.StripTranslation
import MoTWeld.TranslatedArea

/-!
# A real translation of the strip keeps all readings

`readings_center`: if a strip field has all readings, so has the field centered at its median, and this one is centered.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Readings

theorem diffuse_homeo {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X} (e : X ≃ₜ X) {μ : Measure X}
    (hU : e ⁻¹' U = U) (H : diffuseSupport U μ) : diffuseSupport U (μ.map e) := by
  refine ⟨fun x => ?_, fun B hB ho hn => ?_⟩
  · rw [e.measurableEmbedding.map_apply]
    have : e ⁻¹' {x} = {e.symm x} := by
      ext y; simp only [mem_preimage, mem_singleton_iff]; exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [h, e.apply_symm_apply]⟩
    rw [this]; exact H.1 _
  · rw [e.measurableEmbedding.map_apply]
    exact H.2 _ (hU ▸ preimage_mono hB) (ho.preimage e.continuous) (hn.preimage e.surjective)

/-! ## Circles -/

theorem patch_tr (τ : ℝ) {g : Fld quantumStrip} (H : CirclePatch g (points quantumStrip)) :
    CirclePatch (Labelled.tr τ g) (points quantumStrip) := by
  intro K hKU hK
  have hK' : IsCompact ((fun z : ℂ => z + τ) '' K) := hK.image (by fun_prop)
  have hKU' : (fun z : ℂ => z + τ) '' K ⊆ points quantumStrip := image_subset_iff.2 fun z hz => (Labelled.trans_strip τ).2 (hKU hz)
  obtain ⟨δ, hδ, h1, h2⟩ := H _ hKU' hK'
  obtain ⟨η, hη, h3⟩ := hK.exists_cthickening_subset_open quantumStrip.isOpen hKU
  refine ⟨min δ (η / 2), lt_min hδ (half_pos hη), ?_, fun z hz r hr => ?_⟩
  · simp only [Labelled.quantumCircle_trans]
    exact h1.comp (f := fun p : ℂ × ℝ => (p.1 + (τ : ℂ), p.2)) (by fun_prop)
      fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩
  · obtain ⟨h4, h5⟩ := h2 _ (mem_image_of_mem _ hz) r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    refine ⟨(Labelled.ball_trans τ).1 h4, ?_⟩
    have h6 : Metric.closedBall z (2 * r) ⊆ points quantumStrip :=
      ((Metric.closedBall_subset_closedBall (by have := hr.2.trans_le (min_le_right _ _); linarith)).trans
        (Metric.closedBall_subset_cthickening hz η)).trans h3
    rw [Labelled.quantumCircle_trans]
    refine h5.congr' ?_
    filter_upwards [S03A2.term_eq (h := Labelled.tr τ g) hr.1 h6, S03A2.term_eq (h := g) hr.1 ((Labelled.ball_trans τ).2 h6)] with n a b
    rw [← a, ← b, Labelled.circleTerm_trans]

/-! ## The shores -/

theorem converges_tr (m : ℝ) (g : Fld quantumStrip) (y ε : ℝ) : InwardConverges (JumpLaw.tr m g) y ε ↔ InwardConverges g (y + m) ε := by
  have h : inwardInner (JumpLaw.tr m g) y ε = inwardInner g (y + m) ε := by
    funext n; unfold inwardInner; rw [JumpLaw.term_tr]
  unfold InwardConverges
  simp only [JumpLaw.term_tr, h, JumpLaw.average_tr]

theorem inward_tr (m : ℝ) {g : Fld quantumStrip} (H : InwardPatch g) : InwardPatch (JumpLaw.tr m g) := by
  intro K hK
  obtain ⟨δ, hδ, h1, h2⟩ := H ((fun y => y + m) '' K) (hK.image (by fun_prop))
  refine ⟨δ, hδ, ?_, fun y hy ε hε => (converges_tr m g y ε).2 (h2 _ (mem_image_of_mem _ hy) ε hε)⟩
  simp only [JumpLaw.average_tr]
  exact h1.comp (f := fun p : ℝ × ℝ => (p.1 + m, p.2)) (by fun_prop) fun p hp => ⟨mem_image_of_mem _ hp.1, hp.2⟩

theorem lengthLimit_tr {γ : ℝ} (m : ℝ) {g : Fld quantumStrip} {ν : Measure ℝ} (H : StripLengthLimit γ g ν) :
    StripLengthLimit γ (JumpLaw.tr m g) (ν.map (JumpLaw.mv m)) := by
  have h := Labelled.vague_homeo (JumpLaw.mv m) (preimage_univ) H
  unfold StripLengthLimit
  rwa [show stripLengthApprox γ (JumpLaw.tr m g) = fun ε => (stripLengthApprox γ g ε).map (JumpLaw.mv m) from funext (JumpLaw.approx_tr γ m g)]

/-! ## All readings -/

/-- **A translation keeps the readings.** -/
theorem readings_tr {γ : ℝ} (m : ℝ) {k : Fld quantumStrip} (H : StripReadings γ k) : StripReadings γ (Labelled.tr m k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  have ha := Labelled.areaLimit_trans m (Labelled.ne_zero_of h4)
  refine ⟨patch_tr m h1, ?_, ?_, ?_, fun s => ?_⟩
  · rw [ha]; exact Labelled.AreaLimit_trans m h2
  · rw [ha]; exact diffuse_homeo _ (Labelled.back_strip m) h3
  · rw [ha, Labelled.map_back_univ]; exact h4
  · obtain ⟨l1, l2, l3, l4⟩ := h5 s
    have e : stripShore (Labelled.tr m k) s = JumpLaw.tr (s.sign * m) (stripShore k s) := JumpLaw.tr_shore m k s
    rw [e]
    dsimp only
    rw [JumpLaw.limit_tr]
    refine ⟨inward_tr _ l1, lengthLimit_tr _ l2, diffuse_homeo _ preimage_univ l3, ?_⟩
    rw [(JumpLaw.mv _).measurableEmbedding.map_apply, preimage_univ]; exact l4

/-- **The centered field** has all readings and is centered; its total area is the old one. -/
theorem readings_center {γ : ℝ} {k : Fld quantumStrip} (H : StripReadings γ k) :
    centeredStrip γ (centerDiskAtMedian γ k) ∧ StripReadings γ (centerDiskAtMedian γ k) ∧
      areaLimit γ (centerDiskAtMedian γ k) univ = areaLimit γ k univ := by
  refine ⟨Labelled.centered_center H.2.1 H.2.2.2.1, ?_, ?_⟩
  · rw [Labelled.center_tr]; exact readings_tr _ H
  · rw [Labelled.center_tr, Labelled.areaLimit_trans _ (Labelled.ne_zero_of H.2.2.2.1), Labelled.map_back_univ]

end MoT.Weld.Readings
