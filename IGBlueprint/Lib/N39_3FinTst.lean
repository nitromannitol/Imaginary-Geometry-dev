import IGBlueprint.Lib.N39_3FinShift
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.ChartChoice

/-!
# Node 39.3: the truncated test

`tstn_tst`: a truncated test which reports a fork agrees with the test. `measurable_tstn`: it is Borel in the field. `tstn_restrict`:
it reads the field in the last buffered window only. `meas_inside`: the forks in a bounded open set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin (tst pick mem_buf buf_le exists_buf measurable_rd meas_none meas_some_image)

variable {ob : ℂ × Patch → Option Fork} {W B : Window}

theorem pick_trunc {Y : ℕ → Option Fork} {n : ℕ} {a : Fork} (h : pick (fun i => if i ≤ n then Y i else none) = some a) :
    pick Y = some a := by
  unfold pick at h ⊢
  split_ifs at h with h1
  have h2 := Nat.sInf_mem (s := {i | (if i ≤ n then Y i else none) ≠ none}) h1
  set i := sInf {i | (if i ≤ n then Y i else none) ≠ none} with hi
  have hin : i ≤ n := by
    by_contra h3
    exact h2 (ite_eq_right h3)
  have h3 : Y i ≠ none := by
    have h2' : (if i ≤ n then Y i else none) ≠ none := h2
    rwa [ite_eq_left hin] at h2'
  have h4 : sInf {i | Y i ≠ none} = i := by
    refine le_antisymm (Nat.sInf_le h3) (le_csInf ⟨i, h3⟩ fun j hj => ?_)
    by_contra h5
    push Not at h5
    refine Nat.notMem_of_lt_sInf (hi ▸ h5) ?_
    change (if j ≤ n then Y j else none) ≠ none
    rw [ite_eq_left (h5.le.trans hin)]
    exact hj
  rw [ite_eq_left ⟨i, h3⟩, h4]
  exact (ite_eq_left hin).symm.trans h

theorem tstn_tst {n : ℕ} {z : ℂ} {h : Fld B} {a : Fork} (ha : tstn ob W n z h = some a) : tst ob W z h = some a :=
  pick_trunc ha

theorem measurable_pick {α : Type} [MeasurableSpace α] {Y : ℕ → α → Option Fork} (hY : ∀ n, Measurable (Y n)) :
    Measurable fun x => pick fun n => Y n x := by
  have hs : ∀ n, MeasurableSet {x | Y n x ≠ none} := fun n => ((hY n) meas_none).compl
  have hi : Measurable fun x => sInf {n | Y n x ≠ none} := by
    refine measurable_to_countable' fun n => ?_
    have e : (fun x => sInf {n | Y n x ≠ none}) ⁻¹' {n} =
        ({x | Y n x ≠ none} ∩ ⋂ m ∈ Finset.range n, {x | Y m x ≠ none}ᶜ) ∪
          (if n = 0 then ⋂ m, {x | Y m x ≠ none}ᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq,
        Finset.mem_range]
      constructor
      · intro h
        rcases {n | Y n x ≠ none}.eq_empty_or_nonempty with h0 | h0
        · right
          rw [h0, Nat.sInf_empty] at h
          rw [ite_eq_left h.symm]
          exact mem_iInter.2 fun m hm => (h0 ▸ hm : m ∈ (∅ : Set ℕ)).elim
        · left
          exact ⟨h ▸ Nat.sInf_mem h0, fun m hm => Nat.notMem_of_lt_sInf (h.symm ▸ hm)⟩
      · rintro (⟨h1, h2⟩ | h)
        · exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨n, h1⟩ fun m hm => not_lt.1 fun h => h2 m h hm)
        · split_ifs at h with h0
          · have : {n | Y n x ≠ none} = ∅ := eq_empty_of_forall_notMem fun m hm => mem_iInter.1 h m hm
            rw [this, Nat.sInf_empty, h0]
          · exact h.elim
    rw [e]
    refine ((hs n).inter (Finset.measurableSet_biInter _ fun m _ => (hs m).compl)).union ?_
    split_ifs
    · exact MeasurableSet.iInter fun m => (hs m).compl
    · exact MeasurableSet.empty
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {x : α | ∃ n, Y n x ≠ none} = ⋃ n, {x | Y n x ≠ none} := by ext; simp
    exact this ▸ MeasurableSet.iUnion hs
  · exact (measurable_from_prod_countable_right (f := fun p : ℕ × α => Y p.1 p.2) hY).comp (hi.prodMk measurable_id)

theorem buf_mono (W : Window) {i n : ℕ} (h : i ≤ n) : AnnularTrial.buffered W i ≤ AnnularTrial.buffered W n := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_buf.1 hz
  have h4 : (i : ℝ) ≤ n := by exact_mod_cast h
  refine mem_buf.2 ⟨h1, by linarith, lt_of_le_of_lt ?_ h3⟩
  exact inv_anti₀ (by positivity) (by linarith)

/-- The closure of a buffered window of a bounded window. -/
theorem buf_closure (n : ℕ) : IsCompact (closure (points (AnnularTrial.buffered W n))) ∧
    closure (points (AnnularTrial.buffered W n)) ⊆ points W := by
  have h1 : closure (points (AnnularTrial.buffered W n)) ⊆ {z | ‖z‖ ≤ n + 1 ∧ (n + 1 : ℝ)⁻¹ ≤ infDist z (points W)ᶜ} := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_infDist_pt _)))
    obtain ⟨-, h2, h3⟩ := mem_buf.1 hz
    exact ⟨h2.le, h3.le⟩
  constructor
  · refine (isBounded_iff_forall_norm_le.2 ⟨n + 1, fun z hz => ?_⟩).isCompact_closure
    exact (h1 (subset_closure hz)).1
  · intro z hz
    by_contra h2
    have h3 : infDist z (points W)ᶜ = 0 := infDist_zero_of_mem h2
    have h4 := (h1 hz).2
    rw [h3] at h4
    exact absurd h4 (not_le.2 (by positivity))

theorem measurable_tstn (hm : Measurable ob) (n : ℕ) (hW : AnnularTrial.buffered W n ≤ B) (z : ℂ) :
    Measurable fun h : Fld B => tstn ob W n z h := by
  refine measurable_pick (Y := fun i (h : Fld B) =>
    if i ≤ n then ob (z, ⟨AnnularTrial.buffered W i, restrictField (AnnularTrial.buffered W i) h⟩) else none) fun i => ?_
  by_cases hi : i ≤ n
  · simp only [ite_eq_left hi]
    exact (measurable_rd hm ((buf_mono W hi).trans hW)).comp (measurable_const.prodMk measurable_id)
  · simp only [ite_eq_right hi]
    exact measurable_const

theorem tstn_restrict (n : ℕ) (hW : AnnularTrial.buffered W n ≤ B) (z : ℂ) (h : Fld B) :
    tstn ob W n z (restrictField (AnnularTrial.buffered W n) h) = tstn ob W n z h := by
  unfold tstn
  congr 1
  funext i
  split_ifs with hi
  · rw [N28_2Fin.restrict_restrict (buf_mono W hi) hW]
  · rfl

/-- The forks in an open set. -/
theorem meas_inside {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {a : Fork | a.union ⊆ O} := by
  have h : ∀ i, MeasurableSet {a : Fork | Disjoint (a i).finiteTrace Oᶜ} := fun i =>
    (show Measurable fun a : Fork => a i from measurable_pi_apply i) (N4_1.measurableSet_disjoint_finiteTrace hO.isClosed_compl)
  convert (h 0).inter (h 1) using 1
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff, Fork.union, union_subset_iff, disjoint_compl_right_iff_subset]

theorem closed_union (a : Fork) : IsClosed a.union :=
  (ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)

end IGBlueprint.Lib.N39_3Fin
