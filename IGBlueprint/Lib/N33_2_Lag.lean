import IGBlueprint.Lib.N33_2_StoppedEvent

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 18: the lagged stopped sigma fields decrease to the stopped past. -/

namespace IGBlueprint.Lib.N33_2

theorem Lag {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (U : Window) (P : Measure Ω) [IsProbabilityMeasure P] (e : Visits Ω Y) (he : e.valid U P)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F) (S : Ω → ℝ≥0∞)
    (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    ∃ J : ℕ → MeasurableSpace Ω, Antitone J ∧ (∀ n, J n ≤ mΩ) ∧
      (⨅ n, J n) = hs.measurableSpace ∧ ∀ n : ℕ,
      let d : ℝ≥0 := ((n : ℝ≥0)+1)⁻¹
      let L := J n
      ∀ D : Set Ω, MeasurableSet[L] D ↔ MeasurableSet[mΩ] D ∧
      ∀ t : ℝ≥0, MeasurableSet[F (t+d)] (D ∩ {x | S x ≤ (t : ℝ≥0∞)}) := by
  have hSF : ∀ t d : ℝ≥0, MeasurableSet[F (t+d)] {x | S x ≤ (t : ℝ≥0∞)} :=
    fun t d => F.mono (le_self_add) _ (hs t)
  let J : ℕ → MeasurableSpace Ω := fun n =>
    { MeasurableSet' := fun D => MeasurableSet[mΩ] D ∧
        ∀ t : ℝ≥0, MeasurableSet[F (t + ((n : ℝ≥0)+1)⁻¹)] (D ∩ {x | S x ≤ (t : ℝ≥0∞)})
      measurableSet_empty := ⟨MeasurableSet.empty, fun t => by
        rw [empty_inter]; exact @MeasurableSet.empty Ω (F _)⟩
      measurableSet_compl := fun D hD => ⟨hD.1.compl, fun t => by
        have e1 : Dᶜ ∩ {x | S x ≤ (t : ℝ≥0∞)} =
            {x | S x ≤ (t : ℝ≥0∞)} \ (D ∩ {x | S x ≤ (t : ℝ≥0∞)}) := by
          ext x
          simp only [mem_inter_iff, mem_compl_iff, mem_diff, mem_setOf_eq]
          tauto
        rw [e1]
        exact (hSF t _).diff (hD.2 t)⟩
      measurableSet_iUnion := fun D hD => ⟨MeasurableSet.iUnion fun i => (hD i).1, fun t => by
        rw [iUnion_inter]
        exact MeasurableSet.iUnion fun i => (hD i).2 t⟩ }
  refine ⟨J, fun n m hnm D hD => ⟨hD.1, fun t => ?_⟩, fun n D hD => hD.1,
    le_antisymm (fun D hD => ?_) (le_iInf fun n D hD => ?_), fun n D => Iff.rfl⟩
  · refine F.mono (add_le_add le_rfl (inv_anti₀ (by positivity) ?_)) _ (hD.2 t)
    exact add_le_add (Nat.cast_le.2 hnm) le_rfl
  · have hD' : ∀ n, MeasurableSet[J n] D := MeasurableSpace.measurableSet_iInf.1 hD
    refine StoppedEvent U P e he F hf S hs hl D (hD' 0).1 fun t => ?_
    refine (hf t _).2 ⟨(hD' 0).1.inter (F.le _ _ (hs t)), fun u hu => ?_⟩
    have hpos : (0:ℝ) < (u:ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 hu)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hlt : t + ((n : ℝ≥0)+1)⁻¹ < u := by
      rw [← NNReal.coe_lt_coe]
      push_cast
      rw [one_div] at hn
      linarith
    exact ((hf _ _).1 ((hD' n).2 t)).2 u hlt
  · exact ⟨hs.measurableSpace_le _ hD,
      fun t => F.mono (le_self_add) _ (((hs.measurableSet D).1 hD).2 t)⟩

end IGBlueprint.Lib.N33_2
