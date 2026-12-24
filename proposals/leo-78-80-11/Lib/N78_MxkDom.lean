import IGBlueprint.Lib.N79_1RulLawKer

/-!
# Node 78.1, `success_dom`: countably many laws of a family dominate all of them

`count_union`: a family of null measurable sets has a countable part whose union covers each member up to a null set.
`count_dom`: maps `f i` of one finite law, and events `s i k` of the values such that two maps agree where both are in the events of the same `k`:
countably many of the laws dominate all of them on the union of the events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N78_Mxk

/-- **The countable essential union.** -/
theorem count_union {Z I : Type} [MeasurableSpace Z] [Nonempty I] (ν : Measure Z) [IsFiniteMeasure ν] (A : I → Set Z)
    (hA : ∀ i, NullMeasurableSet (A i) ν) : ∃ c : ℕ → I, ∀ i, ν (A i \ ⋃ n, A (c n)) = 0 := by
  set m : ℝ≥0∞ := ⨆ c : ℕ → I, ν (⋃ n, A (c n)) with hm
  obtain ⟨v, -, hv, hvr⟩ := exists_seq_tendsto_sSup (S := range fun c : ℕ → I => ν (⋃ n, A (c n))) (range_nonempty _) (OrderTop.bddAbove _)
  choose w hw using hvr
  have hle : ∀ c : ℕ → I, ν (⋃ n, A (c n)) ≤ m := fun c => le_iSup (fun c : ℕ → I => ν (⋃ n, A (c n))) c
  let c : ℕ → I := fun n => w n.unpair.1 n.unpair.2
  have hsub : ∀ k, (⋃ n, A (w k n)) ⊆ ⋃ n, A (c n) := fun k => iUnion_subset fun n => by
    refine subset_iUnion_of_subset (Nat.pair k n) ?_
    simp [c]
  have hc : ν (⋃ n, A (c n)) = m := by
    refine le_antisymm (hle c) ?_
    have h1 : Tendsto v atTop (𝓝 m) := hv
    refine le_of_tendsto' h1 fun k => ?_
    rw [← hw k]
    exact measure_mono (hsub k)
  refine ⟨c, fun i => ?_⟩
  have hU : NullMeasurableSet (⋃ n, A (c n)) ν := NullMeasurableSet.iUnion fun n => hA _
  let c' : ℕ → I := fun n => Nat.casesOn n i c
  have h2 : (⋃ n, A (c' n)) = (⋃ n, A (c n)) ∪ (A i \ ⋃ n, A (c n)) := by
    rw [union_sdiff_self]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact Or.inr hn
      | succ n => exact Or.inl ⟨n, hn⟩
    · rintro (⟨n, hn⟩ | h)
      · exact ⟨n + 1, hn⟩
      · exact ⟨0, h⟩
  have h3 := hle c'
  rw [h2, measure_union₀ ((hA i).diff hU) disjoint_sdiff_self_right.aedisjoint, hc] at h3
  have h4 : m ≠ ∞ := by rw [← hc]; exact measure_ne_top _ _
  have h5 : m + ν (A i \ ⋃ n, A (c n)) ≤ m + 0 := by simpa using h3
  exact le_antisymm ((ENNReal.add_le_add_iff_left h4).1 h5) bot_le

/-- **Countably many laws dominate.** -/
theorem count_dom {Z T I : Type} [MeasurableSpace Z] [MeasurableSpace T] [Nonempty I] (ν : Measure Z) [IsFiniteMeasure ν] (f : I → Z → T)
    (hf : ∀ i, AEMeasurable (f i) ν) (V : Set T) (hV : MeasurableSet V) (s : I → ℕ → Set T) (hs : ∀ i k, MeasurableSet (s i k))
    (hsV : ∀ i, V ⊆ ⋃ k, s i k) (hag : ∀ i j k z, f i z ∈ V ∩ s i k → f j z ∈ V ∩ s j k → f i z = f j z) :
    ∃ c : ℕ → ℕ → I, ∀ i (B : Set T), MeasurableSet B → (∀ k n, (ν.map (f (c k n))).restrict V B = 0) → (ν.map (f i)).restrict V B = 0 := by
  have hn : ∀ k i, NullMeasurableSet (f i ⁻¹' (V ∩ s i k)) ν := fun k i => (hf i).nullMeasurableSet_preimage (hV.inter (hs i k))
  choose c hc using fun k => count_union ν (fun i => f i ⁻¹' (V ∩ s i k)) (hn k)
  refine ⟨c, fun i B hB h0 => ?_⟩
  have hr : ∀ j, (ν.map (f j)).restrict V B = ν (f j ⁻¹' (B ∩ V)) := fun j => by
    rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable (hf j) (hB.inter hV)]
  rw [hr]
  refine measure_mono_null (t := ⋃ k, ((f i ⁻¹' (V ∩ s i k) \ ⋃ n, f (c k n) ⁻¹' (V ∩ s (c k n) k)) ∪ ⋃ n, f (c k n) ⁻¹' (B ∩ V))) ?_ ?_
  · rintro z ⟨hzB, hzV⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsV i hzV)
    refine mem_iUnion.2 ⟨k, ?_⟩
    by_cases h : z ∈ ⋃ n, f (c k n) ⁻¹' (V ∩ s (c k n) k)
    · obtain ⟨n, h1⟩ := mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨n, ?_⟩)
      show f (c k n) z ∈ B ∩ V
      rw [← hag i (c k n) k z ⟨hzV, hk⟩ h1]
      exact ⟨hzB, hzV⟩
    · exact Or.inl ⟨⟨hzV, hk⟩, h⟩
  · refine measure_iUnion_null fun k => measure_union_null (hc k i) (measure_iUnion_null fun n => ?_)
    rw [← hr]
    exact h0 k n

end IGBlueprint.Lib.N78_Mxk
