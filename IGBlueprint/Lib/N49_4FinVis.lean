import IGBlueprint.Lib.N49_4FinDefs
import IGBlueprint.Lib.N19_1CorFill
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N35_4Fin
import IGBlueprint.Lib.N49_2FinAsm

/-!
# Node 49.4: the chord of a filling word

`graph_ae`: a property of almost every chord holds for the path read from the field. `visitStep`: the chord visits every boundary point.
`area_ae`: it has no area. `lists`: the two lists exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N49_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **From the law of the chord to the field.** -/
theorem graph_ae {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) {p : Curve → Prop} (h1 : ∀ᵐ c ∂chordal K w, p c) :
    ∀ᵐ g ∂w.field K, p (graphPath K w g) := by
  have h := N15_6.fieldGraph_graphPath hK hw
  rw [← N15_6.paired_fst hK hw] at h1
  have h2 : ∀ᵐ x ∂paired K w, p (graphPath K w x.2) := by
    filter_upwards [h.2, ae_of_ae_map measurable_fst.aemeasurable h1] with x h2 h3
    rw [h2]; exact h3
  have hs : (paired K w).map Prod.snd = w.field K := N37_3.paired_snd hK hw
  have hP := N7_1F.isProb_word K w
  have hsb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hfin : IsFiniteMeasure (paired K w) := by
    refine ⟨?_⟩
    have h3 : (paired K w) univ = (w.field K) univ := by rw [← hs, Measure.map_apply measurable_snd MeasurableSet.univ]; rfl
    rw [h3]; exact measure_lt_top _ _
  rw [← hs]
  exact N22_1Fin.ae_map_of_ae' measurable_snd ⟨Curve × HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id,
    ae_of_all _ fun _ => rfl⟩ ⟨HField, inferInstance, hsb, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩ h2

/-- **The step `VisitStep`.** -/
theorem visitStep : VisitStep := by
  intro K w hK hw
  have hK0 : 0 < K := by linarith [hK.1]
  have h0 := fun s : Side => graph_ae hK0 hw.1.1 (N15_2.filled_of_points (chordal K w) s fun x hx =>
    N19_1Cor.visit_filling hK.1 hw (show x ≠ 0 by rintro rfl; cases s <;> simp [Side.ray] at hx))
  filter_upwards [h0 .left, h0 .right, N49_3Fin.graph_side hK0 hw.1] with g h1 h1' h2
  intro v hv
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · rw [← h2.2.1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rcases lt_trichotomy x 0 with h | rfl | h
    · exact h1 ⟨x, by show 0 < Side.sign .left * x; simp [Side.sign]; exact h, rfl⟩
    · rw [Complex.ofReal_zero, ← h2.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact h1' ⟨x, by show 0 < Side.sign .right * x; simp [Side.sign]; exact h, rfl⟩

/-- The chord has no area. -/
theorem area_ae {K : ℝ} (hK : narrow K) {w : Word} (hw : w.ordered) : ∀ᵐ g ∂w.field K, volume (graphPath K w g).finiteTrace = 0 := by
  have hK0 : 0 < K := by linarith [hK.1]
  exact graph_ae hK0 hw ((N35_4Fin.n35_4 K hK0 hK.2).1 w hw).2

theorem lists : Lists := by
  refine ⟨?_, N49_2Fin.exists_inHalf⟩
  have := CurveBorel.sph_secondCountable
  have hp : pole ∈ frontier half := N17_2Far.pole_mem_frontier
  have : Nonempty (frontier half) := ⟨⟨pole, hp⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (frontier half)
  refine ⟨fun n => Nat.casesOn n pole fun m => (d m : Sph), ?_, ⟨0, rfl⟩, fun x hx => ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hp
    | succ m => exact (d m).2
  · have h1 := map_mem_closure (f := ((↑) : frontier half → Sph)) continuous_subtype_val (hd ⟨x, hx⟩) (t := range fun m => (d m : Sph))
      (by rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩)
    refine closure_mono ?_ h1
    rintro _ ⟨m, rfl⟩; exact ⟨m + 1, rfl⟩

end IGBlueprint.Lib.N49_4Fin
