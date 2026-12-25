import IGBlueprint.Fields

/-!
# 3.J3, part B: a measure which is finite on compact sets, as an s-finite kernel

The area is an arbitrary element of `Measure ℂ`; to be measurable jointly with the chart it is replaced by an s-finite kernel which agrees
with it on `U` if it is finite on the compact subsets of `U`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J2

/-- The measure `m` itself as a kernel. -/
def selfK : Kernel (Measure ℂ) ℂ := ⟨id, measurable_id⟩

theorem meas_level {A : Set ℂ} (hA : MeasurableSet A) (j : ℕ) :
    MeasurableSet {m : Measure ℂ | (j : ℝ≥0∞) ≤ m A ∧ m A < j + 1} :=
  (measurableSet_le measurable_const (Measure.measurable_coe hA)).inter (measurableSet_lt (Measure.measurable_coe hA) measurable_const)

/-- `m` on `A` if `j ≤ m A < j + 1`, else zero. -/
def piece {A : Set ℂ} (hA : MeasurableSet A) (j : ℕ) : Kernel (Measure ℂ) ℂ :=
  Kernel.piecewise (meas_level hA j) (selfK.restrict hA) 0

theorem piece_apply {A : Set ℂ} (hA : MeasurableSet A) (j : ℕ) (m : Measure ℂ) {B : Set ℂ} (hB : MeasurableSet B) :
    piece hA j m B = if (j : ℝ≥0∞) ≤ m A ∧ m A < j + 1 then m (B ∩ A) else 0 := by
  unfold piece
  rw [Kernel.piecewise_apply]
  by_cases h : (j : ℝ≥0∞) ≤ m A ∧ m A < j + 1
  · rw [ite_eq_left h, ite_eq_left (show m ∈ {m : Measure ℂ | (j : ℝ≥0∞) ≤ m A ∧ m A < j + 1} from h), Kernel.restrict_apply' _ _ _ hB]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show m ∉ {m : Measure ℂ | (j : ℝ≥0∞) ≤ m A ∧ m A < j + 1} from h)]
    simp

instance {A : Set ℂ} (hA : MeasurableSet A) (j : ℕ) : IsFiniteKernel (piece hA j) := by
  refine ⟨⟨j + 1, by simp, fun m => ?_⟩⟩
  rw [piece_apply hA j m .univ]
  split_ifs with h
  · rw [univ_inter]; exact h.2.le
  · exact bot_le

theorem exists_cpt (U : Window) : ∃ K : ℕ → Set ℂ, (∀ n, IsCompact (K n) ∧ K n ⊆ points U) ∧ ⋃ n, K n = points U := by
  obtain ⟨F, h1, h2, h3, h4⟩ := IsOpen.exists_iUnion_isClosed U.isOpen
  refine ⟨fun n => Metric.closedBall 0 n ∩ F n, fun n => ⟨(isCompact_closedBall _ _).inter_right (h1 n), inter_subset_right.trans (h2 n)⟩, ?_⟩
  refine subset_antisymm (iUnion_subset fun n => inter_subset_right.trans (h2 n)) fun z hz => ?_
  have hz' : z ∈ ⋃ n, F n := by rw [h3]; exact hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz'
  obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
  refine mem_iUnion.2 ⟨max n k, ?_, h4 (le_max_left n k) hn⟩
  rw [mem_closedBall_zero_iff]
  exact hk.trans (by exact_mod_cast le_max_right n k)

/-- **The area as an s-finite kernel.** -/
theorem exists_kernel (U : Window) : ∃ κ : Kernel (Measure ℂ) ℂ, IsSFiniteKernel κ ∧
    ∀ m : Measure ℂ, (∀ K, IsCompact K → K ⊆ points U → m K < ⊤) → ∀ B, MeasurableSet B → κ m B = m (B ∩ points U) := by
  obtain ⟨K, hK, hU⟩ := exists_cpt U
  have hA : ∀ n, MeasurableSet (disjointed K n) := fun n => MeasurableSet.disjointed (fun i => (hK i).1.measurableSet) n
  refine ⟨Kernel.sum fun p : ℕ × ℕ => piece (hA p.1) p.2, inferInstance, fun m hm B hB => ?_⟩
  rw [Kernel.sum_apply' _ _ hB, ENNReal.tsum_prod']
  have h1 : ∀ n, ∑' j : ℕ, piece (hA n) j m B = m (B ∩ disjointed K n) := by
    intro n
    have hf : m (disjointed K n) ≠ ⊤ := ((measure_mono (disjointed_subset K n)).trans_lt (hm _ (hK n).1 (hK n).2)).ne
    obtain ⟨y, hy⟩ : ∃ y : ℝ≥0, (y : ℝ≥0∞) = m (disjointed K n) := ⟨_, ENNReal.coe_toNNReal hf⟩
    have e : ∀ j : ℕ, ((j : ℝ≥0∞) ≤ m (disjointed K n) ∧ m (disjointed K n) < j + 1) ↔ j = ⌊y⌋₊ := by
      intro j
      rw [← hy, eq_comm, Nat.floor_eq_iff bot_le]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
      · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    simp only [piece_apply (hA n) _ m hB, e]
    exact tsum_ite_eq _ _
  simp only [h1]
  rw [← hU, ← iUnion_disjointed, inter_iUnion, measure_iUnion (fun i j hij => ((disjoint_disjointed K) hij).mono inter_subset_right inter_subset_right)
    fun n => hB.inter (hA n)]

end MoT.S03J2
