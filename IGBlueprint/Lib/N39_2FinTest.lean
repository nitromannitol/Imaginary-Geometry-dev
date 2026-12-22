import IGBlueprint.Lib.N39_2FinFork
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N31_1FinN5Loc
import IGBlueprint.Lib.N28_2FinJoint

/-!
# Node 39.2: the test on buffered windows

`tst ob W z h` is `AnnularTrial.test` for the reader `ob`. It is Borel in the seed and the field (`measurable_tst`), it reads
the pinned field in `W` only (`tst_pin`), and if every reading reports the fork `X` exactly when `X` is in the window, then so
does the test (`tst_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- The first reading which is not empty. -/
def pick (Y : ℕ → Option Fork) : Option Fork := if ∃ n, Y n ≠ none then Y (sInf {n | Y n ≠ none}) else none

/-- The test of `AnnularTrial` for a reader. -/
def tst (ob : ℂ × Patch → Option Fork) {B : Window} (W : Window) (z : ℂ) (h : Fld B) : Option Fork :=
  pick fun n => ob (z, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) h⟩)

variable {ob : ℂ × Patch → Option Fork} {W B : Window}

theorem buf_open (W : Window) (n : ℕ) :
    IsOpen {z ∈ points W | ‖z‖ < n + 1 ∧ (n + 1 : ℝ)⁻¹ < infDist z (points W)ᶜ} :=
  W.isOpen.inter ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_infDist_pt _)))

theorem mem_buf {n : ℕ} {z : ℂ} : z ∈ points (AnnularTrial.buffered W n) ↔
    z ∈ points W ∧ ‖z‖ < n + 1 ∧ (n + 1 : ℝ)⁻¹ < infDist z (points W)ᶜ := by
  change z ∈ interior _ ↔ _
  rw [(buf_open W n).interior_eq]
  rfl

theorem buf_le (W : Window) (n : ℕ) : AnnularTrial.buffered W n ≤ W := fun _ hz => (mem_buf.1 hz).1

/-- A compact subset of the window is in a buffered window. -/
theorem exists_buf {S : Set ℂ} (hS : IsCompact S) (hW : (points W)ᶜ.Nonempty) (h : S ⊆ points W) :
    ∃ n, S ⊆ points (AnnularTrial.buffered W n) := by
  obtain ⟨R, hR⟩ := hS.isBounded.exists_norm_le
  have hc : IsClosed (points W)ᶜ := W.isOpen.isClosed_compl
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn hne (continuous_infDist_pt (points W)ᶜ).continuousOn
  have hd : 0 < infDist v (points W)ᶜ := (hc.notMem_iff_infDist_pos hW).1 fun h' => h' (h hv)
  obtain ⟨n₁, h1⟩ := exists_nat_gt R
  obtain ⟨n₂, h2⟩ := exists_nat_one_div_lt hd
  refine ⟨max n₁ n₂, fun w hw => mem_buf.2 ⟨h hw, ?_, ?_⟩⟩
  · have : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
    linarith [hR w hw]
  · refine lt_of_le_of_lt ?_ (h2.trans_le (hmin hw))
    rw [one_div]
    have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
    exact inv_anti₀ (by positivity) (by linarith)

theorem tst_eq {S : Set ℂ} (hS : IsCompact S) (hW : (points W)ᶜ.Nonempty) {X : Fork} {z : ℂ} {h : Fld B}
    (hY : ∀ n, ob (z, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) h⟩) =
      if S ⊆ points (AnnularTrial.buffered W n) then some X else none) :
    tst ob W z h = if S ⊆ points W then some X else none := by
  unfold tst
  rw [show (fun n => ob (z, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) h⟩)) =
    fun n => if S ⊆ points (AnnularTrial.buffered W n) then some X else none from funext hY]
  unfold pick
  by_cases hs : S ⊆ points W
  · obtain ⟨n, hn⟩ := exists_buf hS hW hs
    have hne : ∃ n, (if S ⊆ points (AnnularTrial.buffered W n) then some X else none) ≠ none :=
      ⟨n, by simp [hn]⟩
    have h1 := Nat.sInf_mem (s := {n | (if S ⊆ points (AnnularTrial.buffered W n) then some X else none) ≠ none}) hne
    rw [ite_eq_left hne, ite_eq_left hs]
    by_contra h2
    exact h1 (ite_eq_right fun h4 => h2 (ite_eq_left h4))
  · have h1 : ∀ n, ¬ S ⊆ points (AnnularTrial.buffered W n) := fun n h => hs (h.trans (buf_le W n))
    rw [ite_eq_right hs, ite_eq_right]
    rintro ⟨n, hn⟩
    exact hn (ite_eq_right (h1 n))

theorem meas_none {α : Type} [MeasurableSpace α] : MeasurableSet ({none} : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)

theorem meas_some_image {α : Type} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet (some '' A : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨A, hA, rfl⟩)

theorem measurable_rd (hm : Measurable ob) {O : Window} (hO : O ≤ B) :
    Measurable fun x : ℂ × Fld B => ob (x.1, ⟨O, restrictField O x.2⟩) :=
  hm.comp (measurable_fst.prodMk ((N30_4FinCap.measurable_mkPatch O).comp
    ((N2_3R.measurable_restrictField hO).comp measurable_snd)))

theorem measurable_tst (hm : Measurable ob) (hW : W ≤ B) : Measurable fun x : ℂ × Fld B => tst ob W x.1 x.2 := by
  let Y : ℕ → ℂ × Fld B → Option Fork := fun n x =>
    ob (x.1, ⟨AnnularTrial.buffered W n, restrictField (AnnularTrial.buffered W n) x.2⟩)
  have hY : ∀ n, Measurable (Y n) := fun n => measurable_rd hm ((buf_le W n).trans hW)
  have hs : ∀ n, MeasurableSet {x | Y n x ≠ none} := fun n =>
    ((hY n) meas_none).compl
  have hi : Measurable fun x => sInf {n | Y n x ≠ none} := by
    refine measurable_to_countable' fun n => ?_
    have e : (fun x => sInf {n | Y n x ≠ none}) ⁻¹' {n} =
        ({x | Y n x ≠ none} ∩ ⋂ m ∈ Finset.range n, {x | Y m x ≠ none}ᶜ) ∪
          (if n = 0 then ⋂ m, {x | Y m x ≠ none}ᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, mem_setOf_eq,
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
  · have : {x : ℂ × Fld B | ∃ n, Y n x ≠ none} = ⋃ n, {x | Y n x ≠ none} := by ext; simp
    exact this ▸ MeasurableSet.iUnion hs
  · exact (measurable_from_prod_countable_right (f := fun p : ℕ × (ℂ × Fld B) => Y p.1 p.2) hY).comp (hi.prodMk measurable_id)

theorem moveField_zero' {O : Window} (hO : O ≤ B) (h : Fld B) : moveField O 0 0 h = restrictField O h := by
  have hO' : ∀ w ∈ points O, w + 0 ∈ points B := fun w hw => by rw [add_zero]; exact hO hw
  refine N25_2.fld_ext fun φ => ?_
  rw [N28_2Fin.moveField_apply hO', zero_mul, add_zero, N37_3.restrictField_apply hO]
  congr 1
  rw [N37_3.asTest_eq hO]
  ext v
  rw [N28_2Fin.bk_apply, sub_zero]
  symm
  simp [N37_3.incl, TestFunction.monoCLM_apply, show O ≤ B from hO]

/-- A reader modulo the period does not see the pin. -/
theorem ob_pin {r : ℝ} (hr : 0 < r) (hB : (points B).Nonempty)
    (hmod : ∀ (z : ℂ) (W : Window) (h h' : Fld W), reduceField r h = reduceField r h' → ob (z, ⟨W, h⟩) = ob (z, ⟨W, h'⟩))
    {O : Window} (hO : O ≤ B) (z : ℂ) (h : Fld B) :
    ob (z, ⟨O, restrictField O ((Gauge.turns r).pin h)⟩) = ob (z, ⟨O, restrictField O h⟩) := by
  refine hmod _ _ _ _ ?_
  have := N31_1Fin.reduce_pin (z := 0) (c := 0) hB hr (O := O) (fun w hw => by rw [add_zero]; exact hO hw) h
  rwa [moveField_zero' hO, moveField_zero' hO] at this

/-- The test of a field is the test of its pinned restriction. -/
theorem tst_pin {r : ℝ} (hr : 0 < r) (hW0 : (points W).Nonempty)
    (hmod : ∀ (z : ℂ) (W : Window) (h h' : Fld W), reduceField r h = reduceField r h' → ob (z, ⟨W, h⟩) = ob (z, ⟨W, h'⟩))
    (hW : W ≤ B) (z : ℂ) (h : Fld B) : tst ob W z h = tst ob W z ((Gauge.turns r).localize W h) := by
  unfold tst
  congr 1
  funext n
  have h1 := ob_pin hr hW0 hmod (buf_le W n) z (restrictField W h)
  rw [N28_2Fin.restrict_restrict (buf_le W n) hW] at h1
  exact h1.symm

end IGBlueprint.Lib.N39_2Fin
