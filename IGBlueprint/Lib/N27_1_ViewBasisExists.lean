import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N27_1Decoder

/-! 27.1: a countable family of windows that fits every compact set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def viewBasis (U : ℕ → Window) : Prop :=
  (∀ n, U n ≤ hWin) ∧ ∀ V : Window, V ≤ hWin → ∀ K : Set ℂ, IsCompact K → K ⊆ points V →
    ∃ n, K ⊆ points (U n) ∧ U n ≤ V

theorem ViewBasisExists  :
    ∃ U, viewBasis U := by
  open TopologicalSpace in
  have : Countable {s : Set ℂ // s ∈ countableBasis ℂ} := (countable_countableBasis ℂ).to_subtype
  open TopologicalSpace in
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset {s : Set ℂ // s ∈ countableBasis ℂ})
  have hB := TopologicalSpace.isBasis_countableBasis ℂ
  let U : ℕ → Window := fun n => ⟨points hWin ∩ ⋃ i ∈ e n, (i : Set ℂ),
    hWin.isOpen.inter (isOpen_biUnion fun i _ => hB.isOpen i.2)⟩
  refine ⟨U, fun n => show points hWin ∩ (⋃ i ∈ e n, (i : Set ℂ)) ⊆ points hWin from
    inter_subset_left, fun V hV K hK hKV => ?_⟩
  have hcov : K ⊆ ⋃ i : {i : {s : Set ℂ // s ∈ TopologicalSpace.countableBasis ℂ} |
      (i : Set ℂ) ⊆ points V}, (i.1.1 : Set ℂ) := by
    intro x hx
    obtain ⟨s, hs, hxs, hsV⟩ := hB.exists_subset_of_mem_open (hKV hx) V.isOpen
    exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, hsV⟩, hxs⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun i => hB.isOpen i.1.2) hcov
  obtain ⟨n, hn⟩ := he (t.image Subtype.val)
  refine ⟨n, fun x hx => ⟨hV (hKV hx), ?_⟩, fun x hx => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.1, by rw [hn]; exact Finset.mem_image_of_mem _ hi, hxi⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.2
    rw [hn, Finset.mem_image] at hi
    obtain ⟨j, -, rfl⟩ := hi
    exact j.2 hxi

end IGBlueprint.Lib.N27_1
