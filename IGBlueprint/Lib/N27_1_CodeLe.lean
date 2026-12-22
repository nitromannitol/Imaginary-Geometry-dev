import IGBlueprint.Lib.N27_1Pieces

/-! Node 27.1, piece 14d: a common code bounds winning rays by marked successes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}

/-- Winning rays of the second law have at most the probability of a set carrying the marked
successes of the first. -/
theorem codeLe {u : Background} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {P Q : Measure Ray} {D : Set Ray} (hD : MeasurableSet D)
    (hB : MeasurableSet B) (hb : ∀ w ∈ B, Transfer.won k e w)
    (h : commonCode u k θ e z g L P Q)
    (hd : ∀ᵐ v ∂P, markedSuccess (Passage.ray u.U z v k θ) k e g L → v ∈ D) :
    Q B ≤ P D := by
  obtain ⟨V, -, X, Y, E, F, -, -, -, -, hF, hM⟩ := h
  have key : ∀ i, Q (B ∩ F i) ≤ P D := fun i => by
    obtain ⟨M, h1, h2, hM⟩ := hM i
    have hP : ∀ᵐ v ∂M, markedSuccess (Passage.ray u.U z v.1 k θ) k e g L → v.1 ∈ D := by
      have : ∀ᵐ v ∂M.map Prod.fst,
          markedSuccess (Passage.ray u.U z v k θ) k e g L → v ∈ D := by
        rw [h1]; exact ae_restrict_of_ae hd
      exact ae_of_ae_map measurable_fst.aemeasurable this
    have hsub : (Prod.snd ⁻¹' B : Set (Ray × Ray)) ≤ᵐ[M] (Prod.fst ⁻¹' D : Set (Ray × Ray)) := by
      filter_upwards [hM, hP] with v hv hp hvB
      exact hp (hv.2 (hb _ hvB))
    calc Q (B ∩ F i) = (M.map Prod.snd) B := by rw [h2, Measure.restrict_apply hB]
      _ = M (Prod.snd ⁻¹' B) := Measure.map_apply measurable_snd hB
      _ ≤ M (Prod.fst ⁻¹' D) := measure_mono_ae hsub
      _ = (M.map Prod.fst) D := (Measure.map_apply measurable_fst hD).symm
      _ ≤ P D := by rw [h1]; exact Measure.restrict_le_self _
  set G : ℕ → Set Ray := fun N => B ∩ ⋂ i ∈ Ici N, F i with hG
  have hmono : Monotone G := fun a b hab =>
    inter_subset_inter_right _ (biInter_subset_biInter_left (Ici_subset_Ici.2 hab))
  have hcov : B ≤ᵐ[Q] ⋃ N, G N := by
    filter_upwards [hF] with w hw hwB
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hw (hb w hwB))
    exact mem_iUnion.2 ⟨N, hwB, mem_iInter₂.2 fun i hi => hN i hi⟩
  calc Q B ≤ Q (⋃ N, G N) := measure_mono_ae hcov
    _ = ⨆ N, Q (G N) := hmono.measure_iUnion
    _ ≤ P D := iSup_le fun N => (measure_mono (inter_subset_inter_right _
        (biInter_subset_of_mem (self_mem_Ici : N ∈ Ici N)))).trans (key N)

end Bound
end Items
end IGBlueprint.Lib.N27_1.Q025
