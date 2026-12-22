import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 26: membership in the stopped sigma field from the fixed-time traces. -/

namespace IGBlueprint.Lib.N33_2

theorem StoppedEvent {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) (D : Set Ω) (hD : MeasurableSet D)
    (ht : ∀ t : ℝ≥0, MeasurableSet[F t] (D ∩ {x | S x ≤ (t : ℝ≥0∞)})) :
    MeasurableSet[hs.measurableSpace] D := by
  refine (hs.measurableSet D).2 ⟨?_, ht⟩
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = ⋃ n : ℕ, D ∩ {x | S x ≤ ((n : ℝ≥0) : ℝ≥0∞)} := ⟨_, rfl⟩
  have hBm : MeasurableSet[⨆ t, F t] B := by
    rw [hB]
    exact MeasurableSet.iUnion fun n => le_iSup (fun t => F t) (n : ℝ≥0) _ (ht n)
  have hBD : B ⊆ D := by
    rw [hB]; exact iUnion_subset fun n => inter_subset_left
  have hEa : MeasurableSet (D \ B) := hD.diff ((iSup_le F.le) _ hBm)
  have hnull : ∀ᵐ x ∂P, x ∉ D \ B := by
    filter_upwards [hl] with x hx hxE
    have hfin : S x ≠ ⊤ := ne_top_of_lt hx
    obtain ⟨n, hn⟩ := exists_nat_gt (S x).toNNReal
    apply hxE.2
    rw [hB]
    refine mem_iUnion.2 ⟨n, hxE.1, ?_⟩
    change S x ≤ ((n : ℝ≥0) : ℝ≥0∞)
    rw [← ENNReal.coe_toNNReal hfin]
    exact ENNReal.coe_le_coe.2 hn.le
  have hE0 : MeasurableSet[F 0] (D \ B) := by
    refine (hf 0 (D \ B)).2 ⟨hEa, fun u _ => ⟨∅, @MeasurableSet.empty Ω (observed (e.record u)), ?_⟩⟩
    filter_upwards [hnull] with x hx
    exact ⟨fun h => (hx h).elim, fun h => h.elim⟩
  have hDE : D = B ∪ D \ B := (union_sdiff_cancel hBD).symm
  rw [hDE]
  exact hBm.union (le_iSup (fun t => F t) 0 _ hE0)

end IGBlueprint.Lib.N33_2
