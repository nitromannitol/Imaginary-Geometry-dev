import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData

/-!
# 13.C2: real labels for a lexicographic order, and measurable functions of a labelled chain
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace MoT.S13C2

/-- The label of `m`: the total weight of the entries before `m`, the entry `j` having the weight `2⁻ʲ`. -/
def rank (O : ℕ → Prop) (k : ℕ → ℝ ×ₗ ℝ) (m : ℕ) : ℝ :=
  (∑' j, if O j ∧ k j < k m then (2⁻¹ : ℝ≥0∞) ^ j else 0).toReal

theorem rank_fin (O : ℕ → Prop) (k : ℕ → ℝ ×ₗ ℝ) (m : ℕ) :
    (∑' j, if O j ∧ k j < k m then (2⁻¹ : ℝ≥0∞) ^ j else 0) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_ (ENNReal.tsum_le_tsum fun j => ?_)
  · rw [ENNReal.tsum_geometric]; simp
  · split_ifs
    · exact le_rfl
    · exact zero_le

/-- The labels are ordered as the keys. -/
theorem rank_lt {O : ℕ → Prop} {k : ℕ → ℝ ×ₗ ℝ} {m m' : ℕ} (hm : O m) : rank O k m < rank O k m' ↔ k m < k m' := by
  have mono : ∀ {a b : ℕ}, k a ≤ k b → ∀ j, (if O j ∧ k j < k a then (2⁻¹ : ℝ≥0∞) ^ j else 0) ≤
      if O j ∧ k j < k b then (2⁻¹ : ℝ≥0∞) ^ j else 0 := fun {a b} h j => by
    by_cases h1 : O j ∧ k j < k a
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.trans_le h⟩]
    · rw [ite_eq_right h1]; exact zero_le
  constructor
  · intro h
    by_contra hc
    exact h.not_ge (ENNReal.toReal_mono (rank_fin O k m) (ENNReal.tsum_le_tsum (mono (not_lt.1 hc))))
  · intro h
    refine ENNReal.toReal_strict_mono (rank_fin O k m') (ENNReal.tsum_lt_tsum (rank_fin O k m) (mono h.le) (i := m) ?_)
    rw [ite_eq_right (fun h => lt_irrefl _ h.2), ite_eq_left ⟨hm, h⟩]
    exact ENNReal.pow_pos (by simp) _

theorem meas_rank {X : Type*} [MeasurableSpace X] {O : X → ℕ → Prop} {a b : X → ℕ → ℝ}
    (hO : ∀ m, MeasurableSet {x | O x m}) (ha : ∀ m, Measurable fun x => a x m) (hb : ∀ m, Measurable fun x => b x m)
    (m : ℕ) : Measurable fun x => rank (O x) (fun j => toLex (a x j, b x j)) m := by
  refine Measurable.ennreal_toReal (Measurable.tsum fun j => Measurable.ite ?_ measurable_const measurable_const)
  have h := (hO j).inter ((measurableSet_lt (ha j) (ha m)).union
    ((measurableSet_eq_fun (ha j) (ha m)).inter (measurableSet_lt (hb j) (hb m))))
  refine h.congr (Set.ext fun x => ?_)
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, Prod.Lex.toLex_lt_toLex]

/-! ### Optional values -/

theorem meas_occ {Y : Type} [MeasurableSpace Y] {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet {o : Option Y | ∃ y ∈ B, o = some y} := by
  refine (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩) : MeasurableSet (some '' B)).congr ?_
  ext o
  exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩⟩

theorem meas_getD {Y : Type} [MeasurableSpace Y] (d : Y) : Measurable fun o : Option Y => o.getD d := by
  intro B hB
  have h1 := meas_occ hB
  have h2 : MeasurableSet ({none} : Set (Option Y)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  by_cases hd : d ∈ B
  · refine (h1.union h2).congr (Set.ext fun o => ?_)
    cases o <;> simp [hd]
  · refine h1.congr (Set.ext fun o => ?_)
    cases o <;> simp [hd]

end MoT.S13C2
