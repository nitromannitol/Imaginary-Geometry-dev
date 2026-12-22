import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem seed_cover {X : Type} [MeasurableSpace X] (P : Measure X) [IsFiniteMeasure P]
    (Z : Set ℂ) (B : ℂ → Set X) (hb : ∀ z, MeasurableSet (B z)) :
    ∃ C : Set ℂ, C.Countable ∧ C ⊆ Z ∧
      ∀ z ∈ Z, ∀ᵐ x ∂P, x ∈ B z → ∃ w ∈ C, x ∈ B w := by
  set S : Set ℝ≥0∞ := {m | ∃ C : Set ℂ, C.Countable ∧ C ⊆ Z ∧ P (⋃ z ∈ C, B z) = m} with hS
  have hne : S.Nonempty := ⟨_, ∅, countable_empty, empty_subset _, rfl⟩
  obtain ⟨u, _, hu, huS⟩ := exists_seq_tendsto_sSup hne (OrderTop.bddAbove S)
  choose C hC hCZ hPC using huS
  have hc : (⋃ n, C n).Countable := countable_iUnion hC
  have hsub : (⋃ n, C n) ⊆ Z := iUnion_subset hCZ
  have hsup : sSup S ≤ P (⋃ z ∈ ⋃ n, C n, B z) := by
    refine le_of_tendsto' hu fun n => ?_
    rw [← hPC n]
    exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion C n))
  refine ⟨⋃ n, C n, hc, hsub, fun z hz => ?_⟩
  have hbig : P (⋃ w ∈ insert z (⋃ n, C n), B w) ≤ P (⋃ z ∈ ⋃ n, C n, B z) :=
    (le_sSup (show _ ∈ S from ⟨_, hc.insert z, insert_subset hz hsub, rfl⟩)).trans hsup
  have hm : MeasurableSet (⋃ z ∈ ⋃ n, C n, B z) :=
    MeasurableSet.biUnion hc fun z _ => hb z
  have hss : (⋃ z ∈ ⋃ n, C n, B z) ⊆ ⋃ w ∈ insert z (⋃ n, C n), B w :=
    biUnion_subset_biUnion_left (subset_insert _ _)
  have h0 : P ((⋃ w ∈ insert z (⋃ n, C n), B w) \ ⋃ z ∈ ⋃ n, C n, B z) = 0 := by
    rw [measure_diff hss hm.nullMeasurableSet (measure_ne_top _ _)]
    exact tsub_eq_zero_of_le hbig
  refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx hxz => ?_
  have hx1 : x ∈ ⋃ w ∈ insert z (⋃ n, C n), B w :=
    mem_biUnion (mem_insert z _) hxz
  have hx2 : x ∈ ⋃ z ∈ ⋃ n, C n, B z := by
    by_contra h
    exact hx ⟨hx1, h⟩
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx2
  exact ⟨w, hw, hxw⟩
